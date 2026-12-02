# ---------------------------------------------------------------------------
# domain = :complex, rational functions and quadratic fields:
#   integrate_complex_rational_built      rational functions over a real parameter field (Hermite reduction, then
#                                         logarithms, or a pole sum for algebraic poles)
#   integrate_complex_quadratic_rational  rational functions of one √q
#   integrate_complex_quadratic_field     rational functions in one √q of a squarefree quadratic over ℚ
# ---------------------------------------------------------------------------
# Σ S(α)/(x-α) = R/D, with S = R/D' mod D. Check by exact traces in C[α]/D.
function complex_pole_residue(R::UPoly{C}, D::UPoly{C}) where {C}
    m = monic(D)
    invd, _, g = gcdex(deriv(D), m)
    isone(g) || throw(RischError("internal check failed: pole denominator is not squarefree"))
    S = rem(R * invd, m)
    ps = power_sums(m)
    n = degree(m)
    xp = xpoly(C)
    quotient = zero(xp)
    for k in 1:n
        coeff = sum(m.c[j + 1] * ztrace(ps, rem(S * xp^(j - k), m))
                    for j in k:n)
        quotient = quotient + scale(coeff, xp^(k - 1))
    end
    frac(quotient, m) == frac(R, D) || throw(RischError(
        "internal check failed: root-sum partial fractions"))
    S
end

function complex_rational_pole_integral(f::Frac{UPoly{C}}, bd::Builder) where {C}
    rational, R, D = rational_hermite_reduce(f)
    dx(rational) + frac(R, D) == f || throw(RischError(
        "internal check failed: rational Hermite reduction"))
    elementary = frac_term(bd, rational)
    iszero(R) && return elementary
    S = complex_pole_residue(R, D)
    rs = ComplexRationalPoleRootSum(Any[cterm(bd, c) for c in D.c],
                                   Any[cterm(bd, c) for c in S.c], string(bd.x))
    ComplexIntegralWithRootSums(elementary, Any[rs], string(bd.x))
end

# Rationalize in Q(x)[y]/(y^2-q), retaining the original principal square root as y.
function integrate_complex_quadratic_field(f, x; build = nothing, lift = nothing)
    xk = string(x)
    radicals = collect_radicals(f, xk)
    isempty(radicals) && return nothing
    all(((e, _),) -> isinteger(2e) && abs(2e) <= 10_000, radicals) || return nothing
    uterm = radicals[1][2]
    q = radicand_element(uterm, xk)
    (q !== nothing && isone(q.den) && degree(q.num) == 2 &&
     degree(gcd(q.num, deriv(q.num))) == 0) || return nothing
    all(((e, u),) -> radicand_element(u, xk) == q, radicals) || return nothing
    radval = (ue, e) -> ue == q && isinteger(2e) ? Int(2e) : nothing
    el = try
        parse_hyp(f, xk, q, radval)
    catch err
        err isa RischNotImplemented || rethrow()
        return nothing
    end
    bd = Builder(build === nothing ? auto_build(f, x) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    pieces, sums = Any[], Any[]
    if !iszero(el.p)
        p = integrate_complex_variable(frac_term(bd, el.p), x; build = bd.build, lift = bd.lift)
        part, rs = answer_parts(p)
        push!(pieces, part)
        append!(sums, rs)
    end
    if !iszero(el.q)
        term = mk(bd, :*, frac_term(bd, el.q), mk(bd, :sqrt, uterm))
        p = integrate_complex_quadratic_rational(term, x; build = bd.build, lift = bd.lift)
        p === nothing && throw(RischError("internal check failed: quadratic field reduction"))
        part, rs = answer_parts(p)
        push!(pieces, part)
        append!(sums, rs)
    end
    elementary = isempty(pieces) ? bd.lift(0) : length(pieces) == 1 ? pieces[1] : mk(bd, :+, pieces...)
    isempty(sums) ? elementary : ComplexIntegralWithRootSums(elementary, sums, xk)
end

function integrate_complex_quadratic_rational(f, x; build = nothing, lift = nothing)
    bd0 = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                  lift === nothing ? auto_lift(f, x) : lift, x)
    match = complex_quadratic_factor(f, bd0)
    (match === nothing || match[2] === nothing) && return nothing
    multiplier, u, sign = match
    # Parse the multiplier and radicand in the same tower, so their coefficient fields agree.
    combined = Expr(:call, :+, u, multiplier)
    T, _ = build_tower(combined, string(x); minimize = false)
    C = ctype(T)
    ((C === Q || real_param_field(C)) && isempty(T.levels)) || return nothing
    qf, pf = parse_tower(u, T), parse_tower(multiplier, T)
    (isone(qf.den) && degree(qf.num) == 2) || return nothing
    q = qf.num
    if !isone(pf.den) && degree(gcd(q, deriv(q))) > 0
        bd = Builder(bd0.build, bd0.lift, x, T.consts)
        dq = frac(deriv(q))
        rational = sign == 1 ? pf * dq : pf / dq
        y = mk(bd, :sqrt, u)
        dt = frac_term(bd, dq)
        factor = sign == 1 ? mk(bd, :/, y, dt) : mk(bd, :/, dt, y)
        G = complex_rational_pole_integral(rational, bd)
        G isa ComplexIntegralWithRootSums || return mk(bd, :*, factor, G)
        sums = Any[ScaledComplexRootSum(factor, rs, string(x)) for rs in G.rootsums]
        return ComplexIntegralWithRootSums(mk(bd, :*, factor, G.elementary), sums, string(x))
    end
    P = sign == 1 ? pf.num * q : pf.num
    # Hermite reduction: P/(D*y) = (g*y)' + (r + remnum/den)/y.
    g, r, remnum, den = hyp_reduce(q, P, pf.den)
    (dx(g) * frac(q) + g * frac(scale(cfromQ(C, Q(1, 2)), deriv(q))) +
     frac(r) + frac(remnum, den) == frac(P, pf.den)) ||
        throw(RischError("internal check failed: quadratic radical rational reduction"))
    poles = Tuple{C,C}[]
    unresolved = nothing
    if !iszero(remnum)
        roots = degree(den) == 1 ? C[-den.c[1] / den.c[2]] : constant_roots(den)
        if length(roots) == degree(den)
            dd = deriv(den)
            for root in roots
                dval = peval(dd, root)
                iszero(dval) && throw(RischError("internal check failed: repeated radical pole"))
                push!(poles, (root, peval(remnum, root) / dval))
            end
            terms = sum((frac(UPoly{C}(C[residue]), UPoly{C}(C[-root, one(C)]))
                         for (root, residue) in poles); init = zero(frac(remnum, den)))
            terms == frac(remnum, den) || throw(RischError(
                "internal check failed: quadratic radical partial fractions"))
        else
            unresolved = complex_pole_residue(remnum, den)
        end
    end
    bd = Builder(bd0.build, bd0.lift, x, T.consts)
    y = mk(bd, :sqrt, u)
    pieces = Any[]
    iszero(g) || push!(pieces, mk(bd, :*, frac_term(bd, g), y))
    if !iszero(r)
        base = integrate_complex_quadratic_sqrt(mk(bd, :/, bd.lift(1), y), x; build = bd.build, lift = bd.lift)
        base === nothing && throw(RischError("internal check failed: quadratic radical primitive unavailable"))
        push!(pieces, mk(bd, :*, cterm(bd, r.c[1]), base))
    end
    for (root, residue) in poles
        a, b, c = q.c[3], q.c[2], q.c[1]
        value = (a * root + b) * root + c
        iszero(value) && throw(RischError("internal check failed: radical pole is ramified"))
        slope = 2a * root + b
        s = mk(bd, :sqrt, mk(bd, :+, cterm(bd, value), bd.lift(0im)))
        v = mk(bd, :+, x, cterm(bd, -root))
        numerator = mk(bd, :+, cterm(bd, 2value), mk(bd, :*, cterm(bd, slope), v),
                       mk(bd, :*, bd.lift(2), s, y))
        # d log((2q(root) + q'(root)*(x-root) + 2sqrt(q(root))*y)/(x-root))
        # = -sqrt(q(root)) dx/((x-root)*y).
        factor = mk(bd, :/, cterm(bd, -residue), s)
        push!(pieces, mk(bd, :*, factor, mk(bd, :log, mk(bd, :/, numerator, v))))
    end
    elementary = isempty(pieces) ? bd.lift(0) : length(pieces) == 1 ? pieces[1] : mk(bd, :+, pieces...)
    unresolved === nothing && return elementary
    rs = QuadraticPoleRootSum(Any[cterm(bd, c) for c in den.c],
                              Any[cterm(bd, c) for c in unresolved.c],
                              Any[cterm(bd, c) for c in q.c], u, string(x))
    ComplexIntegralWithRootSums(elementary, Any[rs], string(x))
end

# Resolve a quadratic residue RootSum without choosing the sign of its discriminant. The two
# roots are m ± s, s² = δ; the logarithm identities hold up to locally constant multiples of 2πi.
function complex_quad_rootsum(b::Builder, rs::RootSum{C}) where {C}
    degree(rs.poly) == 2 || throw(RischNotImplemented(
        "complex-variable output for residues of degree other than two is not yet implemented"))
    mpoly = monic(rs.poly)
    m = -mpoly.c[2] / cfromQ(C, Q(2))
    δ = m * m - mpoly.c[1]
    xp = xpoly(C)
    u = sum(scale(isempty(w.c) ? zero(C) : w.c[1], xp^(k - 1)) for (k, w) in enumerate(rs.W))
    v = sum(scale(length(w.c) < 2 ? zero(C) : w.c[2], xp^(k - 1)) for (k, w) in enumerate(rs.W))
    p = u + scale(m, v)
    norm = p * p - scale(δ, v * v)
    # Force complex arithmetic for Expr output when δ is a negative real parameter expression.
    s = mk(b, :sqrt, mk(b, :+, cterm(b, δ), b.lift(0im)))
    sv = mk(b, :*, s, poly_term(b, v))
    plus = mk(b, :+, poly_term(b, p), sv)
    minus = mk(b, :+, poly_term(b, p), mk(b, :*, b.lift(-1), sv))
    term = mk(b, :*, s, mk(b, :log, mk(b, :/, plus, minus)))
    iszero(m) ? term : mk(b, :+, mk(b, :*, cterm(b, m), mk(b, :log, poly_term(b, norm))), term)
end

function integrate_complex_rational_built(T::Tower, el, bd::Builder)
    C = ctype(T)
    if is_tfield(C) && degree(el.den) > 2 &&
       (ngens(C, el.den) > MAX_ROOTSUM_GENS ||
        (ngens(C, el.den) >= MAX_ROOTSUM_GENS && degree(el.den) > MAX_RESIDUE_DEGREE4))
        return complex_rational_pole_integral(el, bd)
    end
    res = integrate_rational(el)
    all(q -> q isa QuadLog || q isa QuadAtan, res.quads) ||
        return complex_rational_pole_integral(el, bd)
    rss = RootSum[]
    for (rest, R, D) in res.unresolved
        degree(rest) == 2 || return complex_rational_pole_integral(el, bd)
        append!(rss, root_sums(rest, R, D, string(bd.x); arg = bd.x))
    end
    any(rs -> degree(rs.poly) != 2, rss) && return complex_rational_pole_integral(el, bd)
    part = RationalIntegral(res.rational, res.logs, res.atans, Any[], res.quads)
    total = derivative_of(part) + sum((rootsum_derivative(rs) for rs in rss); init = zero(el))
    total == el || throw(RischError(
        "internal check failed: derivative of the complex-variable result differs from the integrand"))
    elementary = to_term(bd, part)
    isempty(rss) && return elementary
    mk(bd, :+, elementary, (complex_quad_rootsum(bd, rs) for rs in rss)...)
end
