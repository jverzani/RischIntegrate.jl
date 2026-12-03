# ---------------------------------------------------------------------------
# Output of `domain = :complex`:
#  * `complex_real_first`: for integrands free of parameters built from + - * /, integer powers, exp and the
#    trigonometric and hyperbolic functions, the real-mode answer when it is elementary and passes the
#    holomorphic check: ∫ 1/(x⁴ + 1) with logarithms and atan, not a RootSum object; ∫ eˣ sin x as
#    eˣ (sin x - cos x)/2. Real mode runs on Expr in a :real scope of its own and the answer is rebuilt in the
#    caller's term type outside it, so the caller's build and lift only see :complex;
#  * a tidy pass on Expr answers, which the complex routes build by hand: zero terms and unit factors dropped,
#    sqrt(1), exp(0), t^1 and sums of numbers folded (a complex zero beside a symbol kept: it makes √(a + 0im)
#    evaluate at a < 0), A (1/A) and A/A cancelled; √c and
#    log c of a negative literal as i √(-c) and log(-c) + iπ, so that the answer evaluates in Julia (sqrt(-1) throws).
# ---------------------------------------------------------------------------
const REAL_FIRST_OPS = (:+, :-, :*, :/, :exp, :sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth,
                        :sech, :csch)

# f built only from REAL_FIRST_OPS, integer powers, x, numbers and parameters
function real_first_input(t)
    safe_iscall(t) || return true
    args = arguments(t)
    isempty(args) && return true
    n = opname(operation(t))
    if n === :^
        length(args) == 2 || return false
        r = leaf_rational(args[2])
        (r !== nothing && isinteger(r)) || return false
        return real_first_input(args[1])
    end
    n in REAL_FIRST_OPS && all(real_first_input, args)
end

# the real-mode answer of f when it is a term (no RootSum), else nothing. Real mode runs on Expr with the package's
# own builder, in a :real scope of its own, and the answer is rebuilt in the caller's term type outside it: the
# caller's build and lift only ever see :complex (the domain of nested calls is the outer one's)
function complex_real_first(f, x; build, lift, verify::Bool)
    # (no parameters: real mode chooses forms by their signs, erfi(√a x) for a > 0 or atan vs atanh, where complex mode
    # answers for every real value at once)
    (real_first_input(f) && !has_param_not_i(f, string(x))) || return nothing
    # (nor with i: real mode integrates over ℚ(i) and takes real and imaginary parts, ½ log(1 + x²) + i atan x for
    # 1/(x - i), where complex mode writes log(x - i))
    has_imag_unit(f) && return nothing
    # (Expr input with the caller's own build: integrate_rewritten_expr returns an Expr answer as it is, which would
    # skip that build)
    (f isa Expr && build !== nothing && build !== expr_build) && return nothing
    real_answer(fe, xs) = try
        F = Base.ScopedValues.with(CALL_DOMAIN => :real) do
            risch_integrate(fe, xs; build = expr_build, lift = identity, verify = verify)
        end
        # (an elementary answer only: Ei, Si, Ci, polylogarithms and the real forms of real mode have no complex
        # methods, and the complex routes return those as objects that evaluate them; Gaussians go there too)
        (F isa IntegralWithRootSums || !real_first_output(F)) ? nothing : F
    catch err
        (err isa RischNotImplemented || err isa NotElementary || err isa RischError) || rethrow()
        nothing
    end
    try
        integrate_rewritten_expr(f, x, nothing, nothing; build = build, lift = lift, verify = verify, answer = real_answer)
    catch err
        # (the caller's term type cannot build a function of the answer, erfi say: the complex routes decide)
        err isa MethodError || rethrow()
        nothing
    end
end
# (elementary only: the complex routes write Gaussians with erfi throughout, and their answer object evaluates the
# pair of sin(x²) without the cancellation of two erf terms near 0)
const REAL_FIRST_OUT = (:+, :-, :*, :/, :^, :exp, :log, :sqrt, :sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh,
                        :tanh, :coth, :sech, :csch, :atan, :asin, :acos, :asinh, :acosh, :atanh)
real_first_output(t) = !(safe_iscall(t) && !isempty(arguments(t))) ||
    (opname(operation(t)) in REAL_FIRST_OUT && all(real_first_output, arguments(t)))

iszero_lit(t) = t isa Number && iszero(t)
isone_lit(t) = t isa Number && isone(t)
# (a complex zero beside a symbol is kept: √(a + (0 + 0im)) evaluates at a < 0, √a throws; it folds only into a sum
# of numbers, which then stays complex)
iszero_real(t) = t isa Real && iszero(t)
lit(t) = t

function tidy_complex_expr(t)
    t isa Expr || return lit(t)
    (t.head === :call && !isempty(t.args)) || return Expr(t.head, map(tidy_complex_expr, t.args)...)
    op = t.args[1]
    as = Any[tidy_complex_expr(a) for a in t.args[2:end]]
    if op === :+
        all(a -> a isa Number, as) && return sum(as)
        as = Any[a for a in as if !iszero_real(a)]
        isempty(as) && return 0
        return length(as) == 1 ? as[1] : Expr(:call, :+, as...)
    elseif op === :- && length(as) == 2
        iszero_real(as[2]) && return as[1]
        iszero_real(as[1]) && return Expr(:call, :-, as[2])
    elseif op === :*
        any(iszero_lit, as) && return 0
        as = Any[a for a in as if !isone_lit(a)]
        # A·(1/A), A·A^(-1): cancelled
        k = 1
        while k <= length(as)
            a = as[k]
            inv = (a isa Expr && a.head === :call && a.args[1] === :/ && length(a.args) == 3 && isone_lit(a.args[2])) ?
                  a.args[3] : (a isa Expr && a.head === :call && a.args[1] === :^ && length(a.args) == 3 &&
                               a.args[3] == -1) ? a.args[2] : nothing
            j = inv === nothing ? nothing : findfirst(b -> b == inv, as)
            if j !== nothing
                deleteat!(as, sort([k, j]))
                k = 1
            else
                k += 1
            end
        end
        isempty(as) && return 1
        return length(as) == 1 ? as[1] : Expr(:call, :*, as...)
    elseif op === :/ && length(as) == 2
        isone_lit(as[2]) && return as[1]
        iszero_lit(as[1]) && return 0
        as[1] == as[2] && return 1
        # (A·B)/A, (A/A)·B handled above; a quotient A/(A·C) left as it is
    elseif op === :^ && length(as) == 2
        isone_lit(as[2]) && return as[1]
        iszero_lit(as[2]) && return 1
    elseif op === :sqrt && length(as) == 1
        isone_lit(as[1]) && return 1
        iszero_lit(as[1]) && return 0
        # (√c, c < 0, as i √(-c): Julia's sqrt(-1) throws, and the routes had written √(-1 + (0 + 0im)) for it)
        c = as[1] isa Complex && iszero(imag(as[1])) ? real(as[1]) : as[1]
        (c isa Real && c < 0) && return tidy_complex_expr(Expr(:call, :*, :im, Expr(:call, :sqrt, -c)))
    elseif op === :log && length(as) == 1
        # (log c, c < 0, on the principal branch: log(-c) + iπ)
        c = as[1] isa Complex && iszero(imag(as[1])) ? real(as[1]) : as[1]
        (c isa Real && c < 0) && return tidy_complex_expr(Expr(:call, :+, Expr(:call, :log, -c), Expr(:call, :*, :im, :π)))
    elseif op === :exp && length(as) == 1
        iszero_lit(as[1]) && return 1
    end
    Expr(:call, op, as...)
end
# to a fixed point (a fold can expose another)
function tidy_complex_answer(F)
    F isa Expr || return F
    for _ in 1:8
        G = tidy_complex_expr(F)
        G == F && return G
        F = G
    end
    F
end
