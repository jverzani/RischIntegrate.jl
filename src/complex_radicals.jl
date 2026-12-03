# ---------------------------------------------------------------------------
# domain = :complex, powers and radicals, the written branch kept:
#   integrate_complex_affine_power        (a + b x)^p, times rational factors free of x
#   integrate_complex_affine_polynomial   P(x) (a + b x)^p
#   integrate_complex_derivative_power    u′ uᵖ (derivative-divides, written power kept)
#   integrate_complex_power_rde           a rational multiplier of a written power, by an exact RDE
#   integrate_complex_nested_radical(_quotient)  radicals of radicals, by the chain rule
#   integrate_complex_function_radicals   functions of principal roots of affine expressions, by substitution
#   integrate_complex_quadratic_sqrt      √q, 1/√q and rational multiples, q quadratic
# ---------------------------------------------------------------------------
# A single rational power, possibly multiplied or divided by x-independent rational factors.
function complex_affine_power(t, xk::String)
    if safe_iscall(t) && !isempty(arguments(t))
        n, args = opname(operation(t)), arguments(t)
        if n !== :cbrt
            rp = radical_parts(t)
            rp === nothing || return complex_rational_input(rp[2]) ? rp : nothing
        end
        if n === :* || (n === :/ && length(args) == 2) ||
           (n === :inv && length(args) == 1) || (n === :- && length(args) == 1)
            found = nothing
            for (i, a) in enumerate(args)
                if !has_x(a, xk) && complex_rational_input(a)
                    continue
                end
                part = complex_affine_power(a, xk)
                (part === nothing || found !== nothing) && return nothing
                p, u = part
                found = ((n === :inv || (n === :/ && i == 2)) ? -p : p, u)
            end
            return found
        end
    end
    nothing
end

function integrate_complex_affine_power(f, x; build = nothing, lift = nothing)
    rp = complex_affine_power(f, string(x))
    rp === nothing && return nothing
    p, u = rp
    T, el = build_tower(u, string(x))
    (isempty(T.levels) && (ctype(T) === Q || real_param_field(ctype(T))) &&
     isone(el.den) && degree(el.num) <= 1) || return nothing
    bd = Builder(build === nothing ? auto_build(f, x) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x, T.consts)
    degree(el.num) <= 0 && return mk(bd, :*, f, x)
    slope = el.num.c[2]
    denominator = slope * cfromQ(ctype(T), p + 1)
    iszero(denominator) && return nothing
    # Keep the original power: u * u^p = u^(p+1) without changing its principal branch.
    mk(bd, :/, mk(bd, :*, f, u), cterm(bd, denominator))
end

# Extract a single written rational power and its rational multiplier.
function complex_power_factor(t, bd::Builder)
    complex_rational_input(t) && return (t, nothing, nothing, nothing)
    if safe_iscall(t) && opname(operation(t)) !== :cbrt
        rp = radical_parts(t)
        if rp !== nothing
            p, u = rp
            complex_rational_input(u) || return nothing
            return (bd.lift(1), t, p, u)
        end
    end
    safe_iscall(t) && !isempty(arguments(t)) || return nothing
    n, args = opname(operation(t)), arguments(t)
    (n === :* || (n === :/ && length(args) == 2) ||
     (n === :inv && length(args) == 1) || (n === :- && length(args) == 1)) || return nothing
    parts = [complex_power_factor(a, bd) for a in args]
    any(isnothing, parts) && return nothing
    count(part -> part[2] !== nothing, parts) == 1 || return nothing
    idx = findfirst(part -> part[2] !== nothing, parts)
    multiplier = n === :- ? bd.build(-, parts[1][1]) :
                 n === :inv ? mk(bd, :/, bd.lift(1), parts[1][1]) :
                 mk(bd, n, (part[1] for part in parts)...)
    _, power, p, u = parts[idx]
    if n === :inv || (n === :/ && idx == 2)
        power, p = mk(bd, :/, bd.lift(1), power), -p
    end
    multiplier, power, p, u
end

function integrate_complex_affine_polynomial(f, x; build = nothing, lift = nothing)
    bd0 = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                  lift === nothing ? auto_lift(f, x) : lift, x)
    parts = complex_power_factor(f, bd0)
    (parts === nothing || parts[2] === nothing) && return nothing
    multiplier, power, p, u = parts
    T, _ = build_tower(Expr(:call, :+, multiplier, u), string(x); minimize = false)
    C = ctype(T)
    isempty(T.levels) && (C === Q || real_param_field(C)) || return nothing
    factor = parse_tower(multiplier, T)
    radicand = parse_tower(u, T)
    (degree(factor.den) == 0 && isone(radicand.den) && degree(radicand.num) == 1) || return nothing
    P = scale(inv(factor.den.c[1]), factor.num)
    U = radicand.num
    slope = U.c[2]
    root = -U.c[1] / slope
    derivative = P
    factorial_slope = one(C)
    Qpoly = zero(P)
    for k in 0:degree(P)
        denominator = slope * cfromQ(C, p + k + 1) * factorial_slope
        iszero(denominator) && return nothing
        coefficient = peval(derivative, root) / denominator
        Qpoly += scale(coefficient, U^(k + 1))
        derivative = deriv(derivative)
        factorial_slope *= slope * cfromQ(C, Q(k + 1))
    end
    U * deriv(Qpoly) + scale(cfromQ(C, p) * slope, Qpoly) == U * P ||
        throw(RischError("internal check failed: affine power polynomial derivative"))
    bd = Builder(bd0.build, bd0.lift, x, T.consts)
    mk(bd, :*, power, poly_term(bd, Qpoly))
end

# Extract one power or exponential whose argument can be parsed without changing
# written logarithms; all remaining factors must be branch-safe tower expressions.
function complex_substitution_factor(t, bd::Builder, xk::String)
    if safe_iscall(t) && !isempty(arguments(t))
        n = opname(operation(t))
        rp = n === :cbrt ? nothing : radical_parts(t)
        if rp !== nothing
            p, u = rp
            complex_mixed_tower_input(u, xk) || complex_log_tower_input(u, xk) || return nothing
            return (bd.lift(1), t, p, u, false)
        end
        ex = exp_arg(t)
        if ex !== nothing && (complex_mixed_tower_input(ex, xk) || complex_log_tower_input(ex, xk))
            return (bd.lift(1), t, nothing, ex, true)
        end
        args = arguments(t)
        if n === :* || (n === :/ && length(args) == 2) ||
           (n === :inv && length(args) == 1) || (n === :- && length(args) == 1)
            parts = [complex_substitution_factor(a, bd, xk) for a in args]
            any(isnothing, parts) && return nothing
            count(part -> part[2] !== nothing, parts) <= 1 || return nothing
            idx = findfirst(part -> part[2] !== nothing, parts)
            multiplier = n === :- ? bd.build(-, parts[1][1]) :
                         n === :inv ? mk(bd, :/, bd.lift(1), parts[1][1]) :
                         mk(bd, n, (part[1] for part in parts)...)
            idx === nothing && return (multiplier, nothing, nothing, nothing, false)
            _, power, p, u, isexp = parts[idx]
            if n === :inv || (n === :/ && idx == 2)
                isexp && return nothing
                power, p = mk(bd, :/, bd.lift(1), power), -p
            end
            return (multiplier, power, p, u, isexp)
        end
    end
    (complex_mixed_tower_input(t, xk) || complex_log_tower_input(t, xk)) ?
        (t, nothing, nothing, nothing, false) : nothing
end

# Repeated differentiation with respect to u proves polynomial dependence without
# rewriting u or its logarithms. Limit the order to bound work on non-polynomials.
const MAX_COMPLEX_SUBSTITUTION_DEGREE = 8

function complex_substitution_polynomial(T::Tower, ratio, u, du)
    L = maximum(levelof(T, v) for v in (ratio, u, du))
    ratio, u, du = (liftto(T, v, L) for v in (ratio, u, du))
    # A polynomial in u cannot acquire a pole at this tower level where u has none.
    den = ratio.den
    while degree(den) > 0
        common = gcd(den, u.den)
        degree(common) > 0 || return nothing
        den = quo(den, common)
    end
    derivatives = typeof(ratio)[ratio]
    for k in 0:MAX_COMPLEX_SUBSTITUTION_DEGREE
        top = dconst_value(T, derivatives[end])
        if top !== nothing
            C = ctype(T)
            coeffs = fill(zero(C), k + 1)
            for j in k:-1:0
                remainder = derivatives[j + 1]
                for n in (j + 1):k
                    remainder -= lconst(T, cfromQ(C, Q(factorial(n) ÷ factorial(n-j))) * coeffs[n + 1], L) * u^(n-j)
                end
                c = dconst_value(T, remainder)
                c === nothing && return nothing
                coeffs[j + 1] = c / cfromQ(C, Q(factorial(j)))
            end
            return coeffs
        end
        k == MAX_COMPLEX_SUBSTITUTION_DEGREE && return nothing
        push!(derivatives, D(T, L, derivatives[end]) / du)
    end
    nothing
end

function integrate_complex_derivative_power(f, x; build = nothing, lift = nothing)
    bd = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    parts = complex_substitution_factor(f, bd, string(x))
    (parts === nothing || parts[2] === nothing) && return nothing
    multiplier, power, p, u, isexp = parts
    du = term_deriv(bd, u, string(x))
    du === nothing && return nothing
    T = try
        Base.ScopedValues.with(PRESERVE_INPUT_LOGS => true) do
            first(build_tower(Expr(:call, :+, multiplier, du, u), string(x); minimize = false))
        end
    catch err
        err isa RischNotImplemented || rethrow()
        return nothing
    end
    all(lv -> lv.kind in (:exp, :log), T.levels) || return nothing
    all(g -> g.kind in (:sym, :exp, :expi), T.consts) || return nothing
    parsed = Base.ScopedValues.with(PRESERVE_INPUT_LOGS => true) do
        a = parse_tower(multiplier, T)
        b = parse_tower(du, T)
        v = parse_tower(u, T)
        L = maximum(levelof(T, t) for t in (a, b, v))
        a, b, v = (liftto(T, t, L) for t in (a, b, v))
        iszero(b) ? nothing : (a, b, v, L)
    end
    parsed === nothing && return nothing
    a, b, v, L = parsed
    coeffs = complex_substitution_polynomial(T, a / b, v, b)
    coeffs === nothing && return nothing
    C = ctype(T)
    if isexp
        # Q + Q' = P for an exponential factor exp(u).
        result = copy(coeffs)
        for j in (length(result)-1):-1:1
            result[j] -= cfromQ(C, Q(j)) * result[j+1]
        end
    else
        # u Q' + p Q = u P for the original written u^p.
        result = C[zero(C); (coeffs[j+1] / cfromQ(C, p+j+1) for j in 0:(length(coeffs)-1))...]
    end
    q = zero(v)
    for c in reverse(result)
        q = q * v + lconst(T, c, L)
    end
    check = isexp ? D(T, L, q) + b*q :
                    D(T, L, q) + lconst(T, cfromQ(C, p), L)*q*b/v
    check == a || throw(RischError("internal check failed: complex substitution polynomial derivative"))
    outbd = Builder(bd.build, bd.lift, x, T.consts)
    Base.ScopedValues.with(COMPLEX_OUT => true) do
        terms = Any[]
        for (j, c) in enumerate(result)
            iszero(c) && continue
            coeff = cterm(outbd, c)
            term = j == 1 ? coeff : mk(outbd, :*, coeff,
                        j == 2 ? u : mk(outbd, :^, u, outbd.lift(j-1)))
            push!(terms, term)
        end
        polynomial = isempty(terms) ? outbd.lift(0) :
                     length(terms) == 1 ? terms[1] : mk(outbd, :+, terms...)
        mk(outbd, :*, power, polynomial)
    end
end

# Solve Q' + p*u'/u*Q = A without changing the written power u^p.
function integrate_complex_power_rde(f, x; build = nothing, lift = nothing)
    xk = string(x)
    bd = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    parts = complex_substitution_factor(f, bd, xk)
    (parts === nothing || parts[2] === nothing || parts[5]) && return nothing
    a, power, p, u, _ = parts
    du = term_deriv(bd, u, xk)
    du === nothing && return nothing
    T = try
        Base.ScopedValues.with(() -> first(build_tower(Expr(:call, :+, a, du, u), xk; minimize = false)),
                               PRESERVE_INPUT_LOGS => true)
    catch err
        err isa RischNotImplemented || rethrow()
        return nothing
    end
    all(lv -> lv.kind in (:exp, :log), T.levels) || return nothing
    all(g -> g.kind in (:sym, :exp, :expi), T.consts) || return nothing
    a0, u0, du0 = Base.ScopedValues.with(PRESERVE_INPUT_LOGS => true) do
        map(t -> parse_tower(t, T), (a, u, du))
    end
    L = maximum(levelof(T, t) for t in (a0, u0, du0))
    a0, u0, du0 = (liftto(T, t, L) for t in (a0, u0, du0))
    (iszero(u0) || iszero(du0)) && return nothing
    factor = lq(T, p, L) * du0 / u0
    q = try
        rde(T, L, factor, a0)
    catch err
        (err isa RischNotImplemented || err isa NotElementary) || rethrow()
        return nothing
    end
    q === nothing && return nothing
    D(T, L, q) + factor*q == a0 ||
        throw(RischError("internal check failed: complex power differential equation"))
    out = Builder(bd.build, bd.lift, x, T.consts)
    qt = Base.ScopedValues.with(() -> tower_to_term(out, T, q), COMPLEX_OUT => true)
    mk(out, :*, power, qt)
end

# Model each written square root by an indeterminate satisfying r^2 = u;
# this identity does not choose a sign or split a principal branch.
function integrate_complex_nested_radical(f, x; build = nothing, lift = nothing)
    xk = string(x)
    expr = term_to_expr(f)
    candidates = Any[]
    function find_candidates(t)
        isnode(t) || return
        rp = radical_parts(t)
        if rp !== nothing && denominator(rp[1]) == 2 && abs(numerator(rp[1])) <= 15 && has_x(rp[2], xk)
            contains_radical(v) = isnode(v) &&
                (radical_parts(v) !== nothing || any(contains_radical, arguments(v)))
            contains_radical(rp[2]) && push!(candidates, t)
        end
        foreach(find_candidates, arguments(t))
    end
    find_candidates(expr)
    isempty(candidates) && return nothing
    eb = Builder(expr_build, identity, Symbol(xk))
    leaves = Dict{String,Any}()
    collect_leaves!(leaves, f)
    out = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                  lift === nothing ? auto_lift(f, x) : lift, x)
    function rebuild(t)
        t isa Number && return out.lift(t)
        t isa Symbol && return haskey(leaves, string(t)) ? leaves[string(t)] : t
        isnode(t) ? term_rebuild(out, t, Any[rebuild(a) for a in arguments(t)]) : t
    end
    for radical in unique(candidates), reciprocal in (false, true)
        p, radicand = radical_parts(radical)
        shift = Int(numerator(Q(1, 2) - p))
        root = iszero(shift) ? radical : mk(eb, :*, radical, mk(eb, :^, radicand, shift))
        primitive = reciprocal ? mk(eb, :/, 1, root) : root
        derivative = term_deriv(eb, primitive, xk)
        derivative === nothing && continue
        names = Dict{String,Symbol}()
        supported = Ref(true)
        function collect_radicals(t)
            isnode(t) || return
            rp = radical_parts(t)
            if rp !== nothing
                if opname(operation(t)) === :cbrt || denominator(rp[1]) != 2 || abs(numerator(rp[1])) > 15
                    supported[] = false
                else
                    get!(() -> gensym(:radical), names, string(rp[2]))
                end
            end
            foreach(collect_radicals, arguments(t))
        end
        collect_radicals(expr)
        collect_radicals(derivative)
        supported[] || continue
        function formal(t)
            if isnode(t)
                rp = radical_parts(t)
                if rp !== nothing
                    name = names[string(rp[2])]
                    return Expr(:call, :^, name, Int(numerator(rp[1])))
                end
            end
            haskey(names, string(t)) && return Expr(:call, :^, names[string(t)], 2)
            isnode(t) ? Expr(:call, opname(operation(t)), (formal(a) for a in arguments(t))...) : t
        end
        g, dg = formal(expr), formal(derivative)
        (g === nothing || dg === nothing || !complex_rational_input(g) ||
         !complex_rational_input(dg)) && continue
        T = try
            first(build_tower(Expr(:call, :+, g, dg), xk; minimize = false))
        catch err
            err isa RischNotImplemented || rethrow()
            continue
        end
        isempty(T.levels) && (ctype(T) === Q || real_param_field(ctype(T))) || continue
        a, b = unify(T, parse_tower(g, T), parse_tower(dg, T))
        iszero(b) && continue
        ratio = const_value(T, a / b)
        ratio === nothing && continue
        coefficient = cterm(Builder(expr_build, identity, Symbol(xk), T.consts), ratio)
        any(name -> has_leaf(coefficient, string(name)), values(names)) && continue
        return mk(out, :*, rebuild(coefficient), rebuild(primitive))
    end
    nothing
end

# Check a candidate sqrt(W)/sqrt(U) in the formal extension
# r^2 = U, s^2 = W(r). No choice of sign or product rule for roots is made.
function integrate_complex_nested_radical_quotient(f, x; build = nothing, lift = nothing)
    xk = string(x)
    expr = term_to_expr(f)
    outer = Any[]
    function find_outer(t)
        isnode(t) || return
        rp = radical_parts(t)
        if rp !== nothing && abs(rp[1]) == Q(1, 2) && has_x(rp[2], xk)
            push!(outer, rp[2])
        end
        foreach(find_outer, arguments(t))
    end
    find_outer(expr)
    eb = Builder(expr_build, identity, Symbol(xk))
    leaves = Dict{String,Any}()
    collect_leaves!(leaves, f)
    out = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                  lift === nothing ? auto_lift(f, x) : lift, x)
    function rebuild(t)
        t isa Number && return out.lift(t)
        t isa Symbol && return get(leaves, string(t), t)
        isnode(t) ? term_rebuild(out, t, Any[rebuild(a) for a in arguments(t)]) : t
    end
    for w in unique(outer)
        inner = Any[]
        function find_inner(t)
            isnode(t) || return
            rp = radical_parts(t)
            if rp !== nothing && denominator(rp[1]) == 2 && abs(numerator(rp[1])) <= 15
                push!(inner, rp[2])
            end
            foreach(find_inner, arguments(t))
        end
        find_inner(w)
        bases = unique(string.(inner))
        length(bases) == 1 || continue
        u = first(inner)
        complex_rational_input(u) && has_x(u, xk) || continue
        root_w = mk(eb, :sqrt, w)
        root_u = mk(eb, :sqrt, u)
        primitive = mk(eb, :/, root_w, root_u)
        derivative = term_deriv(eb, primitive, xk)
        derivative === nothing && continue
        r, s = gensym(:innerroot), gensym(:outerroot)
        function formal(t, replace_outer = true)
            if isnode(t)
                rp = radical_parts(t)
                if rp !== nothing
                    opname(operation(t)) === :cbrt && return nothing
                    denominator(rp[1]) == 2 && abs(numerator(rp[1])) <= 15 || return nothing
                    name = string(rp[2]) == string(u) ? r :
                           replace_outer && string(rp[2]) == string(w) ? s : nothing
                    name === nothing && return nothing
                    return Expr(:call, :^, name, Int(numerator(rp[1])))
                end
            end
            replace_outer && string(t) == string(w) && return Expr(:call, :^, s, 2)
            string(t) == string(u) && return Expr(:call, :^, r, 2)
            isnode(t) || return t
            args = Any[formal(a, replace_outer) for a in arguments(t)]
            any(isnothing, args) ? nothing : Expr(:call, opname(operation(t)), args...)
        end
        g, dg, wr = formal(expr), formal(derivative), formal(w, false)
        (g === nothing || dg === nothing || wr === nothing ||
         !complex_rational_input(g) || !complex_rational_input(dg) || !complex_rational_input(wr)) && continue
        T = try
            first(build_tower(Expr(:call, :+, g, dg, wr), string(s); minimize = false))
        catch err
            err isa RischNotImplemented || rethrow()
            continue
        end
        isempty(T.levels) && (ctype(T) === Q || real_param_field(ctype(T))) || continue
        a, b, v = parse_tower(g, T), parse_tower(dg, T), parse_tower(wr, T)
        iszero(b) && continue
        v = const_value(T, v)
        v === nothing && continue
        C = ctype(T)
        modulus = UPoly{C}(C[-v, zero(C), one(C)])
        (degree(gcd(a.den, modulus)) == 0 && degree(gcd(b.den, modulus)) == 0) || continue
        p = rem(a.num * b.den, modulus)
        q = rem(b.num * a.den, modulus)
        iszero(q) && continue
        j = findfirst(!iszero, q.c)
        j <= length(p.c) || continue
        ratio = p.c[j] / q.c[j]
        p == scale(ratio, q) || continue
        coefficient = cterm(Builder(expr_build, identity, Symbol(xk), T.consts), ratio)
        # A frontend may flatten W, so impose r² = U on the remaining coefficient too.
        T2 = try
            first(build_tower(Expr(:call, :+, coefficient, u), string(r); minimize = false))
        catch err
            err isa RischNotImplemented || rethrow()
            continue
        end
        isempty(T2.levels) && (ctype(T2) === Q || real_param_field(ctype(T2))) || continue
        c, v2 = parse_tower(coefficient, T2), const_value(T2, parse_tower(u, T2))
        v2 === nothing && continue
        C2 = ctype(T2)
        modulus2 = UPoly{C2}(C2[-v2, zero(C2), one(C2)])
        degree(gcd(c.den, modulus2)) == 0 || continue
        p2, q2 = rem(c.num, modulus2), rem(c.den, modulus2)
        iszero(q2) && continue
        j2 = findfirst(!iszero, q2.c)
        j2 <= length(p2.c) || continue
        ratio2 = p2.c[j2] / q2.c[j2]
        p2 == scale(ratio2, q2) || continue
        coefficient = cterm(Builder(expr_build, identity, Symbol(xk), T2.consts), ratio2)
        has_leaf(coefficient, xk) && continue
        return mk(out, :*, rebuild(coefficient), rebuild(primitive))
    end
    nothing
end

# A written principal nth root of an affine radicand gives the exact local
# substitution x = (t^n-a)/b. Do not equate unrelated radicals or logs.
function complex_function_radicals!(out, t, xk, inside_function = false)
    isnode(t) || return
    rp = radical_parts(t)
    if inside_function && rp !== nothing && opname(operation(t)) !== :cbrt &&
       abs(numerator(rp[1])) == 1 && 2 <= denominator(rp[1]) <= 8 && has_x(rp[2], xk)
        push!(out, (rp[2], Int(denominator(rp[1]))))
    end
    n = opname(operation(t))
    args = arguments(t)
    isfunction = n in (:exp, :sin, :cos, :tan, :cot, :sec, :csc, :atan, :asin, :acos,
                       :sinh, :cosh, :tanh, :coth, :sech, :csch) || exp_arg(t) !== nothing ||
                 (n === :^ && length(args) == 2 && leaf_rational(args[1]) !== nothing &&
                  leaf_rational(args[1]) > 0 && has_x(args[2], xk))
    for (i, a) in enumerate(args)
        complex_function_radicals!(out, a, xk, inside_function || (isfunction && (n !== :^ || i == 2)))
    end
end

# The transformed expression may contain meromorphic functions of rational
# arguments, but no additional radicals or branch-sensitive logarithm identities.
function complex_radical_subst_input(t, xk)
    isnode(t) || return complex_rational_input(t)
    n, args = opname(operation(t)), arguments(t)
    ex = exp_arg(t)
    ex !== nothing && return complex_rational_input(ex)
    if n in (:sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth, :sech, :csch)
        return length(args) == 1 && complex_rational_input(args[1])
    elseif n in (:atan, :asin, :acos)
        return length(args) == 1 && complex_rational_input(args[1])
    elseif n === :^ && length(args) == 2
        p = leaf_rational(args[2])
        p !== nothing && isinteger(p) && return complex_radical_subst_input(args[1], xk)
        base = leaf_rational(args[1])
        return base !== nothing && base > 0 && complex_rational_input(args[2])
    elseif n in (:+, :-, :*, :/, :inv)
        return all(a -> complex_radical_subst_input(a, xk), args)
    end
    false
end

function integrate_complex_function_radicals(f, x; build = nothing, lift = nothing, verify::Bool = true)
    xk = string(x)
    candidates = Tuple{Any,Int}[]
    complex_function_radicals!(candidates, f, xk)
    isempty(candidates) && return nothing
    bd = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    leaves = Dict{String,Any}()
    collect_leaves!(leaves, f)
    for (radicand, n) in unique(candidates)
        complex_rational_input(radicand) || continue
        T, u = build_tower(radicand, xk)
        C = ctype(T)
        isempty(T.levels) && (C === Q || real_param_field(C)) &&
            isone(u.den) && degree(u.num) == 1 || continue
        eb = Builder(expr_build, identity, :x, T.consts)
        a, b = cterm(eb, u.num.c[1]), cterm(eb, u.num.c[2])
        t = gensym(:radical)
        xsub = :((($t)^$n - $a)/$b)
        target = string(radicand)
        function transform(v)
            rp = radical_parts(v)
            if rp !== nothing && string(rp[2]) == target
                k = n * rp[1]
                isinteger(k) || return nothing
                return Expr(:call, :^, t, Int(numerator(k)))
            end
            isnode(v) || return string(v) == xk ? xsub : term_to_expr(v)
            mapped = Any[transform(z) for z in arguments(v)]
            any(isnothing, mapped) && return nothing
            Expr(:call, opname(operation(v)), mapped...)
        end
        transformed = transform(f)
        transformed === nothing && continue
        complex_radical_subst_input(transformed, string(t)) || continue
        jacobian = :($n * $t^$(n-1) / $b)
        g = :($transformed * $jacobian)
        result = try
            if has_op_in(transformed, (:atan, :asin, :acos))
                risch_integrate(g, t; build = expr_build, lift = identity, verify = verify)
            else
                Base.ScopedValues.with(PRESERVE_INPUT_LOGS => true) do
                    T2, el = build_tower(g, string(t))
                    all(lv -> lv.kind in (:exp, :log), T2.levels) || return nothing
                    all(c -> c.kind in (:sym, :exp, :expi, :log), T2.consts) || return nothing
                    integrate_complex_tower_built(T2, el, Builder(expr_build, identity, t, T2.consts))
                end
            end
        catch err
            (err isa RischNotImplemented || err isa NotElementary) || rethrow()
            nothing
        end
        (result === nothing || result isa ComplexIntegralWithRootSums) && continue
        root = n == 2 ? mk(bd, :sqrt, radicand) : mk(bd, :^, radicand, bd.lift(1//n))
        function back(v)
            v === t && return root
            v isa Number && return bd.lift(v)
            if v isa Symbol
                haskey(leaves, string(v)) && return leaves[string(v)]
                v === :ℯ && return mk(bd, :exp, bd.lift(1))
                return v
            end
            isnode(v) ? term_rebuild(bd, v, Any[back(z) for z in arguments(v)]) : v
        end
        return back(result)
    end
    nothing
end

# For Q = ax² + bx + c and y = √Q, d log(Q′ + 2√a y) = √a dx/y.
# Retaining y avoids replacing √Q with a branch-dependent multiple of another radical.
function integrate_complex_quadratic_sqrt(f, x; build = nothing, lift = nothing)
    rp = complex_affine_power(f, string(x))
    rp === nothing && return nothing
    p, u = rp
    abs(p) == Q(1, 2) || return nothing
    T, el = build_tower(u, string(x))
    C = ctype(T)
    ((C === Q || real_param_field(C)) && isempty(T.levels) &&
     isone(el.den) && degree(el.num) == 2) || return nothing
    q = el.num
    a, b, c = q.c[3], q.c[2], q.c[1]
    Δ = b^2 - 4a*c
    bd = Builder(build === nothing ? auto_build(f, x) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x, T.consts)
    y = mk(bd, :sqrt, u)
    dq = poly_term(bd, deriv(q))
    if iszero(Δ)
        # Q′/y is locally constant when Δ = 0; do not replace y by a chosen root of Q.
        if p == Q(1, 2)
            primitive = mk(bd, :*, cterm(bd, inv(4a)), dq, y)
            return mk(bd, :*, mk(bd, :/, f, y), primitive)
        end
        primitive = mk(bd, :*, cterm(bd, inv(2a)), mk(bd, :/, dq, y), mk(bd, :log, dq))
        return mk(bd, :*, f, y, primitive)
    end
    s = if C === Q
        root = mk(bd, :sqrt, cterm(bd, abs(a)))
        a < 0 ? mk(bd, :*, bd.lift(im), root) : root
    else
        mk(bd, :sqrt, mk(bd, :+, cterm(bd, a), bd.lift(0im)))
    end
    w = mk(bd, :+, dq, mk(bd, :*, bd.lift(2), s, y))
    primitive = mk(bd, :/, mk(bd, :log, w), s)
    if p == Q(1, 2)
        algebraic = mk(bd, :*, cterm(bd, inv(4a)), dq, y)
        primitive = mk(bd, :+, algebraic, mk(bd, :*, cterm(bd, -Δ / (8a)), primitive))
        return mk(bd, :*, mk(bd, :/, f, y), primitive)
    end
    mk(bd, :*, f, y, primitive)
end

# Collect one square-root factor and its rational multiplier without distributing or combining radicals.
function complex_quadratic_factor(t, bd::Builder)
    if complex_rational_input(t)
        return (t, nothing, 0)
    end
    rp = radical_parts(t)
    if rp !== nothing
        p, u = rp
        abs(p) == Q(1, 2) && complex_rational_input(u) || return nothing
        return (bd.lift(1), u, p == Q(1, 2) ? 1 : -1)
    end
    safe_iscall(t) && !isempty(arguments(t)) || return nothing
    n, args = opname(operation(t)), arguments(t)
    (n === :* || (n === :/ && length(args) == 2) ||
     (n === :inv && length(args) == 1) || (n === :- && length(args) == 1)) || return nothing
    parts = [complex_quadratic_factor(a, bd) for a in args]
    any(isnothing, parts) && return nothing
    count(part -> part[2] !== nothing, parts) == 1 || return nothing
    idx = findfirst(part -> part[2] !== nothing, parts)
    multiplier = n === :- ? bd.build(-, parts[1][1]) :
                 n === :inv ? mk(bd, :/, bd.lift(1), parts[1][1]) :
                 mk(bd, n, (part[1] for part in parts)...)
    sign = (n === :inv || (n === :/ && idx == 2)) ? -parts[idx][3] : parts[idx][3]
    multiplier, parts[idx][2], sign
end
