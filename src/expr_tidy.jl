# A last pass over a real-mode Expr answer: literal zeros and ones dropped, numeric factors multiplied into one
# coefficient, nested sums and products flattened, `+ -c u` written `- c u`, and sqrt(1), exp(0), log(1), u^1 folded.
# Every rewrite keeps the value (and the exactness of the numbers); the answer was checked before it.
# (0 + 2 * (1//2 / sqrt(a)) * atan(x / ((1//2 / sqrt(a)) * (2a))) for ∫ 1/(x² + a) was the motivating case)

tidy_num(t) = t isa Number && !(t isa Bool)
tidy_call(t, op) = t isa Expr && t.head === :call && !isempty(t.args) && t.args[1] === op
# (a Rational with denominator 1 as its integer: 2//1 written 2)
tidy_lit(c) = (c isa Rational && isone(denominator(c))) ? numerator(c) : c
# (exact products and sums only: a fold that would overflow, or mix a Float in, is left unfolded)
function tidy_fold(op, a, b)
    (a isa Union{Integer,Rational} && b isa Union{Integer,Rational}) || return nothing
    try
        op === :* ? Base.checked_mul(promote(a, b)...) :
        op === :+ ? Base.checked_add(promote(a, b)...) : nothing
    catch e
        e isa OverflowError ? nothing : rethrow()
    end
end
# (checked_mul has no Rational methods: through the numerators and denominators)
function tidy_fold_rat(op, a, b)
    (a isa Integer && b isa Integer) && return tidy_fold(op, a, b)
    (a isa Union{Integer,Rational} && b isa Union{Integer,Rational}) || return nothing
    try
        op === :* ? a * b : op === :+ ? a + b : nothing
    catch e
        e isa OverflowError ? nothing : rethrow()
    end
end

function tidy_expr_answer(F)
    F isa IntegralWithRootSums && return IntegralWithRootSums(tidy_expr_answer(F.elementary), F.rootsums, F.var)
    F isa Expr || return F
    for _ in 1:8
        G = tidy_real_expr(F)
        G == F && return G
        F = G
    end
    F
end

# the factors of a product: a numeric coefficient, then the factors above and below the line
function tidy_factors!(t, num, den, c, up::Bool)
    if tidy_num(t)
        # (a number below the line divides the coefficient, when that is exact)
        c2 = up ? tidy_fold_rat(:*, c[], t) :
             (t isa Union{Integer,Rational} && !iszero(t)) ? tidy_fold_rat(:*, c[], 1 // t) : nothing
        c2 === nothing ? push!(up ? num : den, t) : (c[] = c2)
    elseif tidy_call(t, :*)
        for a in t.args[2:end]
            tidy_factors!(a, num, den, c, up)
        end
    elseif tidy_call(t, :/) && length(t.args) == 3 && !(tidy_num(t.args[3]) && iszero(t.args[3]))
        # (u / v: the factors of u on this side of the line, those of v on the other)
        tidy_factors!(t.args[2], num, den, c, up)
        tidy_factors!(t.args[3], num, den, c, !up)
    elseif tidy_call(t, :-) && length(t.args) == 2
        c[] = -c[]
        tidy_factors!(t.args[2], num, den, c, up)
    else
        push!(up ? num : den, t)
    end
end

function tidy_product(as)
    num, den, c = Any[], Any[], Ref{Any}(1)
    for a in as
        tidy_factors!(a, num, den, c, true)
    end
    iszero(c[]) && return 0
    # (a factor that appears above and below the line, as written: cancelled)
    k = 1
    while k <= length(num)
        j = findfirst(==(num[k]), den)
        if j !== nothing
            deleteat!(den, j)
            deleteat!(num, k)
        else
            k += 1
        end
    end
    # (u above and √u below, or the other way: √u, as √u² = u for every u ≠ 0)
    for (A, B) in ((num, den), (den, num))
        k = 1
        while k <= length(A)
            j = findfirst(b -> tidy_call(b, :sqrt) && length(b.args) == 2 && b.args[2] == A[k], B)
            if j !== nothing
                A[k] = B[j]
                deleteat!(B, j)
            end
            k += 1
        end
    end
    cl = tidy_lit(c[])
    top = isempty(num) ? Any[] : Any[length(num) == 1 ? num[1] : Expr(:call, :*, num...)]
    bot = isempty(den) ? nothing : length(den) == 1 ? den[1] : Expr(:call, :*, den...)
    if bot === nothing
        isempty(top) && return cl
        isone(cl) && return top[1]
        cl == -1 && return Expr(:call, :-, top[1])
        return length(num) == 1 ? Expr(:call, :*, cl, num[1]) : Expr(:call, :*, cl, num...)
    end
    # (c (num / den): a rational c as its numerator over the denominator, n/d·u/v written n u / (d v))
    if cl isa Rational
        n, d = numerator(cl), denominator(cl)
        u = isempty(top) ? n : isone(n) ? top[1] : n == -1 ? Expr(:call, :-, top[1]) :
            length(num) == 1 ? Expr(:call, :*, n, num[1]) : Expr(:call, :*, n, num...)
        v = length(den) == 1 ? Expr(:call, :*, d, den[1]) : Expr(:call, :*, d, den...)
        return Expr(:call, :/, u, v)
    end
    u = isempty(top) ? cl : isone(cl) ? top[1] : cl == -1 ? Expr(:call, :-, top[1]) :
        length(num) == 1 ? Expr(:call, :*, cl, num[1]) : Expr(:call, :*, cl, num...)
    Expr(:call, :/, u, bot)
end

# a term of a sum as (negative?, magnitude): -u, -c·u, -c (c > 0 a number)
function tidy_negated(t)
    tidy_num(t) && t isa Real && t < 0 && return -t
    tidy_call(t, :-) && length(t.args) == 2 && return t.args[2]
    if tidy_call(t, :*) && length(t.args) >= 3 && tidy_num(t.args[2]) && t.args[2] isa Real && t.args[2] < 0
        c = tidy_lit(-t.args[2])
        rest = t.args[3:end]
        isone(c) && return length(rest) == 1 ? rest[1] : Expr(:call, :*, rest...)
        return Expr(:call, :*, c, rest...)
    end
    if tidy_call(t, :/) && length(t.args) == 3
        n = tidy_negated(t.args[2])
        n === nothing || return Expr(:call, :/, n, t.args[3])
    end
    nothing
end

function tidy_sum(as)
    terms, c = Any[], Ref{Any}(0)
    function add!(t)
        if tidy_call(t, :+)
            foreach(add!, t.args[2:end])
        elseif tidy_call(t, :-) && length(t.args) == 3
            add!(t.args[2])
            add!(tidy_product(Any[-1, t.args[3]]))
        elseif tidy_num(t)
            c2 = tidy_fold_rat(:+, c[], t)
            c2 === nothing ? push!(terms, t) : (c[] = c2)
        else
            push!(terms, t)
        end
    end
    foreach(add!, as)
    iszero(c[]) || pushfirst!(terms, tidy_lit(c[]))
    isempty(terms) && return 0
    # (the first term as it is; each later negative one subtracted)
    s = terms[1]
    for t in terms[2:end]
        n = tidy_negated(t)
        s = n === nothing ? (tidy_call(s, :+) ? Expr(:call, :+, s.args[2:end]..., t) : Expr(:call, :+, s, t)) :
            Expr(:call, :-, s, n)
    end
    s
end

function tidy_real_expr(t)
    t isa Expr || return t
    (t.head === :call && !isempty(t.args)) || return Expr(t.head, map(tidy_real_expr, t.args)...)
    op = t.args[1]
    as = Any[tidy_real_expr(a) for a in t.args[2:end]]
    if op === :+
        return tidy_sum(as)
    elseif op === :- && length(as) == 2
        return tidy_sum(Any[as[1], tidy_product(Any[-1, as[2]])])
    elseif op === :- && length(as) == 1
        return tidy_product(Any[-1, as[1]])
    elseif op === :*
        return tidy_product(as)
    elseif op === :/ && length(as) == 2
        tidy_num(as[2]) && isone(as[2]) && return as[1]
        (tidy_num(as[1]) && iszero(as[1]) && !(tidy_num(as[2]) && iszero(as[2]))) && return 0
        # (n/d of integers stays a Rational: Julia's / would make it a Float)
        if as[1] isa Integer && as[2] isa Integer && !iszero(as[2])
            return tidy_lit(as[1] // as[2])
        end
        # (u / (c v), c a number: through the product, which writes the coefficient once)
        return tidy_product(Any[as[1], Expr(:call, :/, 1, as[2])])
    elseif op === :^ && length(as) == 2
        tidy_num(as[2]) && isone(as[2]) && return as[1]
        tidy_num(as[2]) && iszero(as[2]) && return 1
    elseif op === :sqrt && length(as) == 1
        tidy_num(as[1]) && isone(as[1]) && return 1
        tidy_num(as[1]) && iszero(as[1]) && return 0
    elseif op === :exp && length(as) == 1
        tidy_num(as[1]) && iszero(as[1]) && return 1
    elseif op === :log && length(as) == 1
        tidy_num(as[1]) && isone(as[1]) && return 0
    elseif op === :_₂F₁
        # (a rational parameter stays a quotient, 3/2 for 3//2, as hyp2f1_term writes it: HypergeometricFunctions'
        # _₂F₁ with Rational parameters throws for z near 1)
        as = Any[(a isa Rational && !isone(denominator(a))) ? Expr(:call, :/, numerator(a), denominator(a)) : a for a in as]
    end
    Expr(:call, op, as...)
end
