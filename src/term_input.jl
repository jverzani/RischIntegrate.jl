# ---------------------------------------------------------------------------
# TermInterface front end: term -> ℚ(x)
# ---------------------------------------------------------------------------
safe_iscall(t) = try iscall(t) === true catch; false end

# A term of a symbolic term type that is not a `Number` (SimpleExpressions, SymJ): its answers are built with the
# type's own operations and `maketerm`, which keep constants exact (cos(1), not 0.5403…); other non-`Number` term types
# take `exact_call`. A trait of the term type, true for `Function`s (SimpleExpressions' terms); a package with another
# such type adds a method (SymJ, in its package extension for RischIntegrate):
#     RischIntegrate.symbolic_term_type(::Type{<:MyTerm}) = true
# SymJ's terms stopped being `Function`s in SymJ #310 (to end method invalidations): for a SymJ without that extension
# they are recognized by their module's name.
symbolic_term_type(::Type) = false
symbolic_term_type(::Type{<:Function}) = true
symbolic_term(t) = symbolic_term_type(typeof(t)) || nameof(parentmodule(typeof(t))) === :SymJ

# Numeric leaves of symbolic packages. Besides Julia numbers these include
#  * callable constants (SimpleExpressions represents the `-1` in `x^2 - 1` as a
#    function-like object): evaluated with `t()`, which fails for variables;
#  * `Basic` numbers (SymEngine) and anything else numeric: read from the exact
#    printed form.
# (::Union{Nothing,Q}, asserted: the function recurses, so inference gave up on it, and every caller's denominator(e)
# was a dynamic call, which a package defining denominator for its own numbers invalidates; SymEngine's invalidated
# 30000 method instances, a first SymEngine call of 20 minutes)
leaf_rational(t) = leaf_rational_any(t)::Union{Nothing,Q}
function leaf_rational_any(t)
    t isa Integer && return Q(t)
    t isa Rational && return Q(t)
    t isa AbstractFloat && return isfinite(t) ? rationalize(BigInt, t) : nothing
    # (a callable leaf only: a term of SymJ is callable too, and sqrt(2)() = 1.414… is not the rational 77227930//54608393)
    if symbolic_term(t) && !isnode(t)
        v = try
            t()
        catch
            nothing
        end
        v isa Real && return leaf_rational(v)
    end
    s = string(t)
    (startswith(s, "(") && endswith(s, ")")) && (s = s[nextind(s, 1):prevind(s, lastindex(s))])
    m = match(r"^(-?\d+)(?:\s*/{1,2}\s*(\d+))?$", s)    # 3, -1/2, Symbolics' (1//3), Expr's 1 // 3
    if m !== nothing
        n = parse(BigInt, m.captures[1])
        d = m.captures[2] === nothing ? big(1) : parse(BigInt, m.captures[2])
        return Q(n // d)
    end
    occursin(r"^-?(\d+\.\d*|\.\d+|\d+)([eE][+-]?\d+)?$", s) ?
        rationalize(BigInt, parse(Float64, s)) : nothing
end

# a complex rational leaf (SymEngine prints i·(-1/2) as the one number -1/2*im; Expr's 2im is a Complex) as
# Complex{Rational}, else nothing
function leaf_gaussian(t)
    t isa Complex && return (isfinite(real(t)) && isfinite(imag(t))) ? Complex(Q(rationalize(BigInt, real(t))), Q(rationalize(BigInt, imag(t)))) : nothing
    safe_iscall(t) && !isempty(arguments(t)) && return nothing
    s = replace(string(t), " " => "")
    (startswith(s, "(") && endswith(s, ")")) && (s = s[2:end-1])
    s in ("-im", "-I") && return Complex(Q(0), Q(-1))
    m = match(r"^(?:(-?\d+(?:/{1,2}\d+)?)([+-]))?(-?\d+(?:/{1,2}\d+)?)?\*?(?:im|I)$", s)
    m === nothing && return nothing
    rq(c) = (p = split(c, r"/{1,2}"); length(p) == 1 ? Q(parse(BigInt, p[1])) : Q(parse(BigInt, p[1]) // parse(BigInt, p[2])))
    re = m.captures[1] === nothing ? Q(0) : rq(m.captures[1])
    b = m.captures[3] === nothing ? Q(1) : m.captures[3] == "-" ? Q(-1) : rq(m.captures[3])
    m.captures[2] == "-" && (b = -b)
    Complex(re, b)
end

const OP_ALIASES = Dict(:ln => :log, :// => :/)          # Giac.jl writes log as ln; Expr has 1//3 calls
function opname(op)
    n = op isa Symbol ? op : (op isa Function ? nameof(op) : opname_other(op))
    get(OP_ALIASES, n, n)
end
# other callable operations (e.g. SymEngine's SymFunction("li2")): their name when they have one
function opname_other(op)
    n = try
        nameof(op)
    catch
        nothing
    end
    n isa Symbol ? n : Symbol(string(op))
end

# the integer value of a constant rational function, or nothing
function const_int(f::CXF)
    (isone(f.den) && degree(f.num) <= 0) || return nothing
    c = isempty(f.num.c) ? Q(0) : f.num.c[1]
    isone(denominator(c)) ? Int(numerator(c)) : nothing
end

const NONRATIONAL = (:exp, :log, :sin, :cos, :tan, :cot, :sec, :csc, :atan, :sinh, :cosh, :tanh, :coth, :sech, :csch, :abs, :sqrt, :cbrt)

function parse_rational(t, xk::String)::CXF
    if safe_iscall(t)
        args = arguments(t)
        if !isempty(args)
            n = opname(operation(t))
            n in NONRATIONAL && throw(RischNotImplemented(
                "`$n` is not a rational function; integrands with exp/log towers " *
                "are planned for Stage 2/3 (see the roadmap in Risch.jl)"))
            a = CXF[parse_rational(u, xk) for u in args]
            if n === :+
                return foldl(+, a; init = zero(CXF))
            elseif n === :-
                return length(a) == 1 ? -a[1] : a[1] - foldl(+, a[2:end]; init = zero(CXF))
            elseif n === :*
                return foldl(*, a; init = one(CXF))
            elseif n === :/ && length(a) == 2
                return a[1] / a[2]
            elseif n === :inv && length(a) == 1
                return inv(a[1])
            elseif n === :^ && length(a) == 2
                k = const_int(a[2])
                (k === nothing || abs(k) > 10_000) &&
                    throw(RischNotImplemented("only small integer powers are rational functions"))
                return a[1]^k
            else
                throw(RischNotImplemented("unsupported operation `$n`", t))
            end
        end
    end
    string(t) == xk && return frac(xpoly(Q))
    r = leaf_rational(t)
    r !== nothing && return kconst(r)
    throw(RischNotImplemented("symbol `$t` is not the integration variable; " *
                              "symbolic parameters are not supported yet"))
end
