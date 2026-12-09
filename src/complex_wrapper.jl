# ---------------------------------------------------------------------------
# domain = :complex, the answer object: ComplexIntegralWithRootSums (a local complex antiderivative with implicit
# residue sums or special-function terms that Julia cannot evaluate at complex points: Ei, Si, Ci, Li₂, erf of a
# complex Gaussian), its term types, numeric evaluation F(x => z, a => v, ...), and parameter renaming and
# specialization (RischIntegrate.rename_parameters, RischIntegrate.specialize_parameters; expression input).
# ---------------------------------------------------------------------------
"""
    ComplexIntegralWithRootSums

A local complex antiderivative with implicit algebraic pole or tower residue sums, or with
complex Gaussian, exponential-integral, sine-integral, cosine-integral, or dilogarithm terms. Call it as `F(z)` or
`F(x => z, a => value, ...)`, where parameter values are real. Its logarithms use principal
branches and may jump by constants across their cuts. It is not a symbolic frontend term.

For a rational pole sum, `den` and `residue` are low-to-high polynomial coefficients for
`D` and `S`, representing `sum(S(α) * log(x - α), D(α) = 0)`. A quadratic pole sum
uses the same `D` and `S` with the branch-preserving primitive of
`1 / ((x - α) * sqrt(q(x)))`. Parameter specializations that make poles coincide, or a
pole coincide with a quadratic branch point, require reintegration.
Tower residue sums have the form `sum(α * log(W(α, x)), m(α) = 0)`.
Exponential-integral, cosine-integral, and dilogarithm terms are evaluated numerically on principal branches;
sine-integral terms use their entire complex continuation.
`F(x => z, a => v, ...)` evaluates the answer numerically (the parameters at real values). For expression
input, `RischIntegrate.rename_parameters` and `RischIntegrate.specialize_parameters` rename parameters or
specialize them to exact rational values. The original integrand is kept (`F.integrand`) for those checks; it is not
a derivative of the answer, which is checked numerically when it is made.
"""
struct ComplexIntegralWithRootSums
    elementary::Any
    rootsums::Vector{Any}
    var::String
    integrand::Any
end

ComplexIntegralWithRootSums(elementary, rootsums, var) =
    ComplexIntegralWithRootSums(elementary, rootsums, var, nothing)

# Sum over the roots α of den: residue(α) times the branch-preserving primitive
# of 1/((x-α)√q). Coefficients are terms so parameter substitutions remain available.
struct QuadraticPoleRootSum
    den::Vector{Any}
    residue::Vector{Any}
    q::Vector{Any}
    radicand::Any
    var::String
end

struct ComplexRationalPoleRootSum
    den::Vector{Any}
    residue::Vector{Any}
    var::String
end

struct ComplexTowerRootSum
    poly::Vector{Any}
    coeffs::Vector{Any}
    var::String
end

struct ComplexEiTerm
    c::Any
    p::Any
    arg::Any
    var::String
end

struct ComplexGaussianTerm
    c::Any
    p::Any
    A::Any
    arg::Any
    var::String
end

struct ComplexGaussianPair
    first::ComplexGaussianTerm
    second::ComplexGaussianTerm
    var::String
end

struct ComplexSinintTerm
    c::Any
    arg::Any
    var::String
end

struct ComplexCosintTerm
    c::Any
    arg::Any
    var::String
end

struct ComplexDilogTerm
    c::Any
    v::Any
    k::Any
    var::String
end

# a term of real mode's answer with Ei, Si, Ci, Shi, Chi, li2 or polylog (complex_real_first's fallback), evaluated as
# the answer check evaluates it: those functions by their complex versions, complex_check_fn (2026-12-08)
struct ComplexSpecialTerm
    t::Any
    var::String
end

# real mode's RootSum (RootSum, TermRootSum, ScaledRootSum) in complex_real_first's fallback: Σ α log W(α, x) with
# principal logarithms, a holomorphic antiderivative where no log is on its cut (checked at every sign pattern)
struct ComplexRealRootSum
    rs::Any
    var::String
end

struct ScaledComplexRootSum
    factor::Any
    rootsum::Any
    var::String
end

function validate_complex_parameter_renames(F::ComplexIntegralWithRootSums, names::Vector{String}, targets::Vector{String})
    F.integrand === nothing && throw(RischError("complex RootSum has no stored integrand"))
    length(unique(names)) == length(names) || throw(ArgumentError("duplicate parameter names"))
    length(unique(targets)) == length(targets) || throw(ArgumentError("parameter renaming must be one-to-one"))
    for (name, target) in zip(names, targets)
        (Base.isidentifier(name) && Base.isidentifier(target)) || throw(ArgumentError(
            "parameter names must be identifiers"))
        name == F.var && throw(ArgumentError("the integration variable cannot be renamed as a parameter"))
        target == F.var && throw(ArgumentError("a parameter cannot be renamed to the integration variable"))
        name in ("im", "I", "pi", "π", "ℯ", "e") && throw(ArgumentError(
            "the reserved constant $name is not a parameter"))
        has_leaf(F.integrand, name) || throw(ArgumentError("parameter $name is not present in the integrand"))
        target in ("im", "I", "pi", "π", "ℯ", "e") && throw(ArgumentError(
            "a parameter cannot be renamed to the reserved constant $target"))
        has_leaf(F.integrand, target) && !(target in names) && throw(ArgumentError(
            "parameter $target already exists; merging parameters requires reintegration"))
    end
end

function rename_complex_parameters(F::ComplexIntegralWithRootSums, names::Vector{String},
                                   targets::Vector{String}, rename)
    validate_complex_parameter_renames(F, names, targets)
    ComplexIntegralWithRootSums(rename(F.elementary),
        Any[complex_rename_rootsum(rs, rename) for rs in F.rootsums],
        F.var, rename(F.integrand))
end

"""
    rename_parameters(F::ComplexIntegralWithRootSums, :a => :u, ...)

Simultaneously rename parameters in an expression-based complex RootSum answer. Renames
must be one-to-one and cannot merge an existing parameter or replace the integration
variable. Expression answers only.
"""
function rename_parameters(F::ComplexIntegralWithRootSums, ps::Pair...)
    (F.integrand isa Expr || F.integrand isa Symbol) || throw(ArgumentError(
        "rename_parameters requires an expression-based answer; use the frontend's substitution method"))
    all(p -> p.first isa Symbol && p.second isa Symbol, ps) || throw(ArgumentError(
        "parameter renames must be Symbol => Symbol pairs"))
    names = String[string(p.first) for p in ps]
    targets = String[string(p.second) for p in ps]
    replacements = Dict{Symbol,Symbol}(p.first => p.second for p in ps)
    rename(t) = t isa Symbol ? get(replacements, t, t) :
                t isa Expr && t.head === :call ? Expr(:call, t.args[1], (rename(a) for a in t.args[2:end])...) :
                t isa Expr ? Expr(t.head, (rename(a) for a in t.args)...) : t
    rename_complex_parameters(F, names, targets, rename)
end

function complex_specialization_error(reason)
    throw(ArgumentError("exceptional or unverifiable parameter specialization ($reason); specialize the integrand and reintegrate"))
end

# Preserve the original expression tree until all denominator checks have been made.
function complex_specialized_expr(t, values)
    if safe_iscall(t) && !isempty(arguments(t))
        return Expr(:call, opname(operation(t)), (complex_specialized_expr(a, values) for a in arguments(t))...)
    end
    t isa Complex && iszero(imag(t)) && return real(t)
    get(values, string(t), t)
end

function complex_specialized_zero(t, values, var)
    if safe_iscall(t) && !isempty(arguments(t))
        n, args = opname(operation(t)), arguments(t)
        if exp_arg(t) !== nothing
            return false
        elseif n === :sqrt && length(args) == 1
            return complex_specialized_zero(args[1], values, var)
        elseif n === :* && !isempty(args)
            return any(a -> complex_specialized_zero(a, values, var), args)
        elseif n === :/ && length(args) == 2
            return complex_specialized_zero(args[1], values, var)
        elseif n === :^ && length(args) == 2
            p = leaf_rational(args[2])
            p !== nothing && p > 0 && return complex_specialized_zero(args[1], values, var)
        end
    end
    e = complex_specialized_expr(t, values)
    T, f = try
        Base.ScopedValues.with(() -> build_tower(e, var), PRESERVE_INPUT_LOGS => true)
    catch err
        err isa DivideError && complex_specialization_error("a denominator vanishes")
        err isa RischNotImplemented || rethrow()
        complex_specialization_error("a nonzero condition cannot be checked exactly")
    end
    if !isempty(T.levels)
        (complex_tower_input(e, var) || complex_log_tower_input(e, var) ||
         complex_mixed_tower_input(e, var)) ||
            complex_specialization_error("a nonzero condition cannot be checked in a branch-safe tower")
        all(lv -> lv.kind in (:exp, :log), T.levels) ||
            complex_specialization_error("a nonzero condition cannot be checked in this tower")
    end
    iszero(f)
end

function complex_check_denominators(t, values, var)
    safe_iscall(t) && !isempty(arguments(t)) || return
    n, args = opname(operation(t)), arguments(t)
    for a in args
        complex_check_denominators(a, values, var)
    end
    denominator = if n === :/ && length(args) == 2
        args[2]
    elseif n === :inv && length(args) == 1
        args[1]
    elseif n === :^ && length(args) == 2
        p = leaf_rational(args[2])
        p !== nothing && p < 0 ? args[1] : nothing
    else
        nothing
    end
    denominator === nothing || !complex_specialized_zero(denominator, values, var) ||
        complex_specialization_error("a denominator vanishes")
end

complex_rootsum_terms(rs::ComplexRationalPoleRootSum) = vcat(rs.den, rs.residue)

complex_rootsum_terms(rs::QuadraticPoleRootSum) = vcat(rs.den, rs.residue, rs.q, Any[rs.radicand])

complex_rootsum_terms(rs::ComplexTowerRootSum) = vcat(rs.poly, rs.coeffs)

complex_rootsum_terms(rs::ComplexEiTerm) = Any[rs.c, rs.p, rs.arg]

complex_rootsum_terms(rs::ComplexGaussianTerm) = Any[rs.c, rs.p, rs.A, rs.arg]

complex_rootsum_terms(rs::ComplexGaussianPair) =
    vcat(complex_rootsum_terms(rs.first), complex_rootsum_terms(rs.second))

complex_rootsum_terms(rs::ComplexSinintTerm) = Any[rs.c, rs.arg]

complex_rootsum_terms(rs::ComplexCosintTerm) = Any[rs.c, rs.arg]

complex_rootsum_terms(rs::ComplexDilogTerm) = Any[rs.c, rs.v, rs.k]

complex_rootsum_terms(rs::ComplexSpecialTerm) = Any[rs.t]

complex_rootsum_terms(rs::ComplexRealRootSum) = Any[]

complex_rootsum_terms(rs::ScaledComplexRootSum) = vcat(Any[rs.factor], complex_rootsum_terms(rs.rootsum))

function complex_specialized_polys(groups, values, var)
    terms = [complex_specialized_expr(t, values) for group in groups for t in group]
    combined = Expr(:call, :+, terms...)
    T, _ = build_tower(combined, var; minimize = false)
    C = ctype(T)
    isempty(T.levels) && (C === Q || C === QI || (is_tfield(C) && cbase(C) in (Q, QI))) ||
        complex_specialization_error("polynomial coefficients cannot be checked exactly")
    result = UPoly{C}[]
    for group in groups
        cs = C[]
        for t in group
            f = parse_tower(complex_specialized_expr(t, values), T)
            (degree(f.num) <= 0 && degree(f.den) <= 0) ||
                complex_specialization_error("a coefficient depends on the integration variable")
            push!(cs, iszero(f) ? zero(C) : f.num.c[1] / f.den.c[1])
        end
        push!(result, UPoly{C}(cs))
    end
    result
end

function complex_check_poles(rs::ComplexRationalPoleRootSum, values)
    D, = complex_specialized_polys((rs.den,), values, rs.var)
    degree(D) == length(rs.den) - 1 || complex_specialization_error("pole polynomial degree drops")
    degree(gcd(D, deriv(D))) == 0 || complex_specialization_error("poles coincide")
end

function complex_check_poles(rs::QuadraticPoleRootSum, values)
    D, q = complex_specialized_polys((rs.den, rs.q), values, rs.var)
    degree(D) == length(rs.den) - 1 || complex_specialization_error("pole polynomial degree drops")
    degree(q) == 2 || complex_specialization_error("quadratic degree drops")
    degree(gcd(D, deriv(D))) == 0 || complex_specialization_error("poles coincide")
    degree(gcd(q, deriv(q))) == 0 || complex_specialization_error("quadratic branch points coincide")
    degree(gcd(D, q)) == 0 || complex_specialization_error("a pole meets a branch point")
end

function complex_check_poles(rs::ComplexTowerRootSum, values)
    m, = complex_specialized_polys((rs.poly,), values, rs.var)
    degree(m) == length(rs.poly) - 1 || complex_specialization_error("residue polynomial degree drops")
    degree(gcd(m, deriv(m))) == 0 || complex_specialization_error("residues coincide")
end

function complex_check_poles(rs::ComplexEiTerm, values)
    complex_specialized_zero(rs.arg, values, rs.var) &&
        complex_specialization_error("an exponential integral argument vanishes")
end

function complex_check_poles(rs::ComplexGaussianTerm, values)
    complex_specialized_zero(rs.A, values, rs.var) &&
        complex_specialization_error("a Gaussian quadratic coefficient vanishes")
end

function complex_check_poles(rs::ComplexGaussianPair, values)
    complex_check_poles(rs.first, values)
    complex_check_poles(rs.second, values)
end

complex_check_poles(::ComplexSinintTerm, values) = nothing

complex_check_poles(::ComplexSpecialTerm, values) = nothing

complex_check_poles(::ComplexRealRootSum, values) = nothing

function complex_check_poles(rs::ComplexCosintTerm, values)
    complex_specialized_zero(rs.arg, values, rs.var) &&
        complex_specialization_error("a cosine integral argument vanishes")
end

function complex_check_poles(rs::ComplexDilogTerm, values)
    complex_specialized_zero(rs.v, values, rs.var) &&
        complex_specialization_error("a dilogarithm logarithm argument vanishes")
    complex_specialized_zero(rs.k, values, rs.var) &&
        complex_specialization_error("a dilogarithm scale vanishes")
    difference = Expr(:call, :-, rs.k, rs.v)
    complex_specialized_zero(difference, values, rs.var) &&
        complex_specialization_error("a dilogarithm logarithm argument vanishes")
end

complex_check_poles(rs::ScaledComplexRootSum, values) = complex_check_poles(rs.rootsum, values)

function complex_check_radical_specialization(t, values, var)
    safe_iscall(t) && !isempty(arguments(t)) || return
    rp = radical_parts(t)
    if rp !== nothing && complex_rational_input(rp[2])
        u = rp[2]
        T, original = build_tower(u, var)
        if isempty(T.levels) && isone(original.den) && degree(original.num) in (1, 2)
            T2, specialized = build_tower(complex_specialized_expr(u, values), var)
            isempty(T2.levels) || complex_specialization_error("radicand cannot be checked exactly")
            (isone(specialized.den) && degree(specialized.num) == degree(original.num)) ||
                complex_specialization_error("radicand degree drops")
            if degree(original.num) == 2 && degree(gcd(original.num, deriv(original.num))) == 0
                degree(gcd(specialized.num, deriv(specialized.num))) == 0 ||
                    complex_specialization_error("quadratic branch points coincide")
            end
        end
        return
    end
    for arg in arguments(t)
        complex_check_radical_specialization(arg, values, var)
    end
end

function complex_check_log_specialization(t, values, var)
    safe_iscall(t) && !isempty(arguments(t)) || return
    args = arguments(t)
    for arg in args
        complex_check_log_specialization(arg, values, var)
    end
    if opname(operation(t)) === :log && length(args) == 1
        complex_specialized_zero(args[1], values, var) && complex_specialization_error("a logarithm argument vanishes")
    end
    nothing
end

function specialize_complex_parameters(F::ComplexIntegralWithRootSums, names::Vector{String}, values, replace)
    length(unique(names)) == length(names) || throw(ArgumentError("duplicate parameter names"))
    for name in names
        name == F.var && throw(ArgumentError("the integration variable cannot be specialized as a parameter"))
        name in ("im", "I", "pi", "π", "ℯ", "e") && throw(ArgumentError("reserved constants are not parameters"))
        has_leaf(F.integrand, name) || throw(ArgumentError("parameter $name is not present in the integrand"))
    end
    for t in (F.integrand, F.elementary, (t for rs in F.rootsums for t in complex_rootsum_terms(rs))...)
        complex_check_denominators(t, values, F.var)
    end
    for rs in F.rootsums
        complex_check_poles(rs, values)
    end
    complex_check_radical_specialization(F.integrand, values, F.var)
    complex_check_log_specialization(F.integrand, values, F.var)
    ComplexIntegralWithRootSums(replace(F.elementary),
        Any[complex_rename_rootsum(rs, replace) for rs in F.rootsums], F.var, replace(F.integrand))
end

"""
    specialize_parameters(F::ComplexIntegralWithRootSums, :a => 2, ...)

Specialize expression-based complex RootSum parameters to exact rational values. Conditions
that become identically singular are rejected; integrate the specialized input separately.
"""
function specialize_parameters(F::ComplexIntegralWithRootSums, ps::Pair...)
    (F.integrand isa Expr || F.integrand isa Symbol) || throw(ArgumentError(
        "specialize_parameters requires expression input; use the frontend's substitution method"))
    all(p -> p.first isa Symbol && p.second isa Union{Integer,Rational}, ps) ||
        throw(ArgumentError("specializations must be Symbol => exact rational pairs"))
    values = Dict{String,Any}(string(p.first) => p.second for p in ps)
    replace(t) = t isa Symbol ? get(values, string(t), t) :
                 t isa Expr && t.head === :call ? Expr(:call, t.args[1], (replace(a) for a in t.args[2:end])...) :
                 t isa Expr ? Expr(t.head, (replace(a) for a in t.args)...) : t
    specialize_complex_parameters(F, String[string(p.first) for p in ps], values, replace)
end

function risch_integrate(::ComplexIntegralWithRootSums, x; kw...)
    throw(RischNotImplemented(
        "symbolic integration of a complex RootSum with respect to $x is not implemented"))
end

complex_rename_rootsum(rs::ComplexRationalPoleRootSum, rename) =
    ComplexRationalPoleRootSum(Any[rename(c) for c in rs.den], Any[rename(c) for c in rs.residue], rs.var)

complex_rename_rootsum(rs::QuadraticPoleRootSum, rename) =
    QuadraticPoleRootSum(Any[rename(c) for c in rs.den], Any[rename(c) for c in rs.residue],
                         Any[rename(c) for c in rs.q], rename(rs.radicand), rs.var)

complex_rename_rootsum(rs::ComplexTowerRootSum, rename) =
    ComplexTowerRootSum(Any[rename(c) for c in rs.poly], Any[rename(c) for c in rs.coeffs], rs.var)

complex_rename_rootsum(rs::ComplexEiTerm, rename) =
    ComplexEiTerm(rename(rs.c), rename(rs.p), rename(rs.arg), rs.var)

complex_rename_rootsum(rs::ComplexGaussianTerm, rename) =
    ComplexGaussianTerm(rename(rs.c), rename(rs.p), rename(rs.A), rename(rs.arg), rs.var)

complex_rename_rootsum(rs::ComplexGaussianPair, rename) =
    ComplexGaussianPair(complex_rename_rootsum(rs.first, rename),
                        complex_rename_rootsum(rs.second, rename), rs.var)

complex_rename_rootsum(rs::ComplexSinintTerm, rename) =
    ComplexSinintTerm(rename(rs.c), rename(rs.arg), rs.var)

complex_rename_rootsum(rs::ComplexCosintTerm, rename) =
    ComplexCosintTerm(rename(rs.c), rename(rs.arg), rs.var)

complex_rename_rootsum(rs::ComplexSpecialTerm, rename) = ComplexSpecialTerm(rename(rs.t), rs.var)

complex_rename_rootsum(rs::ComplexRealRootSum, rename) = rs

complex_rename_rootsum(rs::ComplexDilogTerm, rename) =
    ComplexDilogTerm(rename(rs.c), rename(rs.v), rename(rs.k), rs.var)

complex_rename_rootsum(rs::ScaledComplexRootSum, rename) =
    ScaledComplexRootSum(rename(rs.factor), complex_rename_rootsum(rs.rootsum, rename), rs.var)

# RootSums printed as real mode prints its own: RootSum(α -> term(α), poly(α) = 0), polynomials from their low-to-high
# coefficients (zero ones left out)
function show_poly(cs, v::String)
    ts = String[]
    for (k, c) in enumerate(cs)
        show_zero(c) && continue
        cstr = string(c)
        par = occursin(r"[+\-*/ ]", cstr) ? "(" * cstr * ")" : cstr
        push!(ts, k == 1 ? par : (show_one(c) ? "" : par * "*") * (k == 2 ? v : v * "^" * string(k - 1)))
    end
    isempty(ts) ? "0" : join(reverse(ts), " + ")
end

Base.show(io::IO, rs::QuadraticPoleRootSum) =
    print(io, "RootSum(α -> (", show_poly(rs.residue, "α"), ")*∫ dx/((", rs.var, " - α)*sqrt(", rs.radicand, ")), ",
          show_poly(rs.den, "α"), " = 0)")

Base.show(io::IO, rs::ComplexRationalPoleRootSum) =
    print(io, "RootSum(α -> (", show_poly(rs.residue, "α"), ")*log(", rs.var, " - α), ", show_poly(rs.den, "α"), " = 0)")

Base.show(io::IO, rs::ComplexTowerRootSum) =
    print(io, "RootSum(α -> α*log(", show_poly(rs.coeffs, "α"), "), ", show_poly(rs.poly, "α"), " = 0)")

# (printing: a coefficient 1 and a factor exp(0) left out)
show_one(t) = t isa Number ? isone(t) : string(t) == "1"
show_zero(t) = t isa Number ? iszero(t) : string(t) == "0"
show_coeff(io::IO, c) = show_one(c) || print(io, "(", c, ")*")
show_expfactor(io::IO, p) = show_zero(p) || print(io, "exp(", p, ")*")

Base.show(io::IO, rs::ComplexEiTerm) =
    (show_coeff(io, rs.c); show_expfactor(io, rs.p); print(io, "expinti(", rs.arg, ")"))

Base.show(io::IO, rs::ComplexGaussianTerm) =
    (show_coeff(io, rs.c); show_expfactor(io, rs.p);
     print(io, "sqrt(π)/(2*sqrt(", rs.A, "))*erfi(sqrt(", rs.A, ")*(", rs.arg, "))"))

function Base.show(io::IO, rs::ComplexGaussianPair)
    show(io, rs.first)
    print(io, " + ")
    show(io, rs.second)
end

Base.show(io::IO, rs::ComplexSinintTerm) = (show_coeff(io, rs.c); print(io, "sinint(", rs.arg, ")"))

Base.show(io::IO, rs::ComplexCosintTerm) = (show_coeff(io, rs.c); print(io, "cosint(", rs.arg, ")"))

Base.show(io::IO, rs::ComplexSpecialTerm) = print(io, rs.t)

Base.show(io::IO, rs::ComplexRealRootSum) = show(io, rs.rs)

Base.show(io::IO, rs::ComplexDilogTerm) =
    (show_coeff(io, rs.c); print(io, "(log(", rs.v, ")*log(1-(", rs.v, ")/(", rs.k, "))+li2((", rs.v, ")/(", rs.k, ")))"))

function Base.show(io::IO, rs::ScaledComplexRootSum)
    print(io, "(", rs.factor, ") * ")
    show(io, rs.rootsum)
end

function Base.show(io::IO, F::ComplexIntegralWithRootSums)
    first = show_zero(F.elementary)                     # (a zero elementary part left out)
    first || print(io, F.elementary)
    for rs in F.rootsums
        first || print(io, " + ")
        show(io, rs)
        first = false
    end
    first && print(io, "0")
end

complex_root_coeffs(ts, var, z) = ComplexF64[term_value(t, var, z) for t in ts]

complex_poly_value(cs, x) = foldr((c, acc) -> acc * x + c, cs; init = 0.0im)

complex_poly_scale(cs, x) = sum(abs(c) * abs(x)^(k - 1) for (k, c) in enumerate(cs))

function complex_pole_roots(dc, rc)
    all(isfinite, dc) && all(isfinite, rc) && !iszero(dc[end]) ||
        throw(RischError("pole RootSum has singular parameter values"))
    first_nonzero = findfirst(!iszero, dc)
    zero_roots = first_nonzero - 1
    zero_roots <= 1 || throw(RischError(
        "pole RootSum has coincident or numerically indistinguishable poles"))
    roots = first_nonzero == length(dc) ? ComplexF64[] : numeric_roots(dc[first_nonzero:end])
    zero_roots == 1 && push!(roots, 0.0im)
    for (j, α) in enumerate(roots)
        (isfinite(α) && abs(complex_poly_value(dc, α)) <= 1e-8 * complex_poly_scale(dc, α)) ||
            throw(RischError("numeric root finding failed for pole RootSum"))
        any(k -> k != j && abs(α - roots[k]) <= 1e-7 * max(1, abs(α), abs(roots[k])),
            eachindex(roots)) && throw(RischError(
                "pole RootSum has coincident or numerically indistinguishable poles"))
    end
    roots
end

function complex_rootsum_value(rs::QuadraticPoleRootSum, z)
    dc = complex_root_coeffs(rs.den, rs.var, z)
    rc = complex_root_coeffs(rs.residue, rs.var, z)
    qc = complex_root_coeffs(rs.q, rs.var, z)
    all(isfinite, qc) || throw(RischError("quadratic pole RootSum has singular parameter values"))
    roots = complex_pole_roots(dc, rc)
    y = sqrt(term_value(rs.radicand, rs.var, z))
    total = 0.0im
    for α in roots
        v = z - α
        qα = complex_poly_value(qc, α)
        s = sqrt(qα)
        (iszero(v) || abs(qα) <= 1e-12 * complex_poly_scale(qc, α)) && throw(RischError(
            "quadratic pole RootSum is singular after parameter specialization"))
        slope = qc[2] + 2qc[3] * α
        w = (2qα + slope * v + 2s * y) / v
        iszero(w) && throw(RischError("quadratic pole RootSum logarithm is singular"))
        total -= complex_poly_value(rc, α) / s * log(w)
    end
    total
end

function complex_rootsum_value(rs::ComplexRationalPoleRootSum, z)
    dc = complex_root_coeffs(rs.den, rs.var, z)
    rc = complex_root_coeffs(rs.residue, rs.var, z)
    roots = complex_pole_roots(dc, rc)
    any(α -> z == α, roots) && throw(RischError("pole RootSum is singular at the evaluation point"))
    sum((complex_poly_value(rc, α) * log(z - α) for α in roots); init = 0.0im)
end

function complex_rootsum_value(rs::ComplexTowerRootSum, z)
    poly = complex_root_coeffs(rs.poly, rs.var, z)
    coeffs = complex_root_coeffs(rs.coeffs, rs.var, z)
    roots = complex_pole_roots(poly, coeffs)
    total = 0.0im
    for α in roots
        w = complex_poly_value(coeffs, α)
        (isfinite(w) && !iszero(w)) || throw(RischError("tower RootSum logarithm is singular"))
        total += α * log(w)
    end
    total
end

function complex_ei(z::ComplexF64)
    iszero(z) && throw(RischError("exponential integral is singular at zero"))
    if iszero(imag(z)) && real(z) > 0
        return ComplexF64(expinti(real(z)))
    end
    -expint(-z) + (signbit(imag(z)) ? -π : π) * im
end

function complex_rootsum_value(rs::ComplexEiTerm, z)
    arg = term_value(rs.arg, rs.var, z)
    term_value(rs.c, rs.var, z) * exp(term_value(rs.p, rs.var, z)) * complex_ei(arg)
end

function complex_rootsum_value(rs::ComplexGaussianTerm, z)
    A = term_value(rs.A, rs.var, z)
    iszero(A) && throw(RischError("Gaussian quadratic coefficient vanishes; reintegrate"))
    s = sqrt(A)
    term_value(rs.c, rs.var, z) * exp(term_value(rs.p, rs.var, z)) *
        sqrt(π) / (2s) * erfi(s * term_value(rs.arg, rs.var, z))
end

function complex_rootsum_value(rs::ComplexGaussianPair, z)
    a, b = rs.first, rs.second
    A = term_value(a.A, rs.var, z)
    B = term_value(b.A, rs.var, z)
    (iszero(A) || iszero(B)) && throw(RischError("Gaussian quadratic coefficient vanishes; reintegrate"))
    w = term_value(a.arg, rs.var, z)
    if max(abs(A*w^2), abs(B*w^2)) <= 4
        # Combine coefficients before summing to avoid cancellation of the two erf values.
        t1 = term_value(a.c, rs.var, z) * exp(term_value(a.p, rs.var, z)) * w
        t2 = term_value(b.c, rs.var, z) * exp(term_value(b.p, rs.var, z)) * w
        total = t1 + t2
        for k in 1:200
            scale = (2k-1) / (k*(2k+1))
            t1 *= A*w^2*scale
            t2 *= B*w^2*scale
            total += t1 + t2
            abs(t1) + abs(t2) <= eps(Float64) * abs(total) && return total
            iszero(t1) && iszero(t2) && return total
        end
        throw(RischError("complex Gaussian pair series did not converge"))
    end
    complex_rootsum_value(a, z) + complex_rootsum_value(b, z)
end

function complex_sinint(z::ComplexF64)
    iszero(imag(z)) && return ComplexF64(sinint(real(z)))
    if abs(z) <= 8
        term = z
        total = z
        for k in 0:199
            term *= -z^2 * (2k + 1) / ((2k + 2) * (2k + 3)^2)
            next = total + term
            next == total && return next
            total = next
        end
        throw(RischError("complex sine integral series did not converge"))
    end
    # Ei(w) - log(w) is entire; subtracting the logarithms removes both branch jumps.
    w = im * z
    w1 = iszero(imag(w)) ? ComplexF64(real(w), 0.0) : w
    w2 = -w
    w2 = iszero(imag(w2)) ? ComplexF64(real(w2), 0.0) : w2
    ((complex_ei(w1) - log(w1)) - (complex_ei(w2) - log(w2))) / (2im)
end

complex_rootsum_value(rs::ComplexRealRootSum, z) = rs_value(rs.rs, rs.var, ComplexF64(z))

complex_rootsum_value(rs::ComplexSpecialTerm, z) = complex_check_value(rs.t, rs.var, ComplexF64(z))

complex_rootsum_value(rs::ComplexSinintTerm, z) =
    term_value(rs.c, rs.var, z) * complex_sinint(ComplexF64(term_value(rs.arg, rs.var, z)))

function complex_cosint(z::ComplexF64)
    iszero(z) && throw(RischError("cosine integral is singular at zero"))
    if iszero(imag(z))
        value = cosint(abs(real(z)))
        return real(z) > 0 ? ComplexF64(value) :
            ComplexF64(value, signbit(imag(z)) ? -π : π)
    end
    if abs(z) <= 8
        term = -z^2 / 4
        total = term
        for k in 1:199
            term *= -z^2 * (2k) / ((2k + 1) * (2k + 2)^2)
            next = total + term
            next == total && return Base.MathConstants.eulergamma + log(z) + next
            total = next
        end
        throw(RischError("complex cosine integral series did not converge"))
    end
    # In the right half-plane Ci(z) = -(E1(i z) + E1(-i z))/2.
    # Reflect the left half-plane and restore the principal logarithm's jump.
    left = real(z) < 0
    u = left ? -z : z
    w = ComplexF64(-imag(u), iszero(real(u)) ? 0.0 : real(u))
    value = -(expint(w) + expint(-w)) / 2
    left ? value + (signbit(imag(z)) ? -π : π) * im : value
end

complex_rootsum_value(rs::ComplexCosintTerm, z) =
    term_value(rs.c, rs.var, z) * complex_cosint(ComplexF64(term_value(rs.arg, rs.var, z)))

function complex_rootsum_value(rs::ComplexDilogTerm, z)
    v = term_value(rs.v, rs.var, z)
    k = term_value(rs.k, rs.var, z)
    (iszero(v) || iszero(k) || v == k) && throw(RischError("dilogarithm expression is singular"))
    w = v / k
    term_value(rs.c, rs.var, z) * (log(v) * log(1 - w) + li2(w))
end

complex_rootsum_value(rs::ScaledComplexRootSum, z) =
    term_value(rs.factor, rs.var, z) * complex_rootsum_value(rs.rootsum, z)

function (F::ComplexIntegralWithRootSums)(z::Number)
    value = term_value(F.elementary, F.var, z) +
        sum((complex_rootsum_value(rs, z) for rs in F.rootsums); init = 0.0im)
    isfinite(value) || throw(RischError("complex integral is singular or non-finite at the evaluation point"))
    value
end

function (F::ComplexIntegralWithRootSums)(p::Pair, ps::Pair...)
    (string(p.first) == F.var && p.second isa Number) || throw(ArgumentError(
        "first pair must give a numeric value for $(F.var)"))
    all(q -> q.second isa Real && string(q.first) != F.var, ps) || throw(ArgumentError(
        "parameter values must be real numbers for leaves other than $(F.var)"))
    names = string.([q.first for q in ps])
    length(unique(names)) == length(names) || throw(ArgumentError("duplicate parameter values"))
    Base.ScopedValues.with(LEAF_VALUES => Dict{String,ComplexF64}(
        string(q.first) => ComplexF64(q.second) for q in ps)) do
        F(p.second)
    end
end
