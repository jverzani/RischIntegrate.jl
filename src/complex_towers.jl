# ---------------------------------------------------------------------------
# domain = :complex, exp/log towers: integrate_complex_tower_built (the Risch algorithm over the tower, with residue
# sums and the special terms Ei, Si, Ci, erf, Li₂ in complex form), and the checks of those special terms
# ---------------------------------------------------------------------------
function check_complex_gaussian(T::Tower, q::SpecialTerm)
    length(T.levels) == 1 && T.levels[1].kind === :exp || return false
    u = T.levels[1].arg
    isone(u.den) && degree(u.num) == 2 && !iszero(q.A) || return false
    j = cinteger(q.A / u.num.c[3])
    j === nothing && return false
    abs(j) <= BIG_POWER || return false
    isone(dx(q.z)) || return false
    lconst(T, q.A, 0) * q.z^2 + lconst(T, q.p, 0) == lq(T, Q(j), 0) * u || return false
    q.deriv == lconst(T, q.c, 1) * theta(T, 1)^Int(j)
end

function check_complex_ei(T::Tower, q::SpecialTerm)
    i = levelof(T, q.deriv)
    1 <= i <= length(T.levels) || return false
    levelof(T, q.z) <= i || return false
    lv = T.levels[i]
    z = liftto(T, q.z, i)
    iszero(z) && return false
    if lv.kind === :exp
        u = liftto(T, lv.arg, i)
        du = D(T, i, u)
        iszero(du) && return false
        cj = dconst_value(T, D(T, i, z) / du)
        cj === nothing && return false
        j = cinteger(cj)
        j === nothing && return false
        abs(j) <= BIG_POWER || return false
        z + lconst(T, q.p, i) == lq(T, Q(j), i) * u || return false
        return q.deriv == lconst(T, q.c, i) * theta(T, i)^Int(j) * D(T, i, z) / z
    elseif lv.kind === :log
        θ = theta(T, i)
        dθ = D(T, i, θ)
        iszero(dθ) && return false
        cj = dconst_value(T, D(T, i, z) / dθ)
        cj === nothing && return false
        j = cinteger(cj)
        j === nothing && return false
        abs(j) <= BIG_POWER || return false
        z + lconst(T, q.p, i) == lq(T, Q(j), i) * θ || return false
        u = liftto(T, lv.arg, i)
        return q.deriv == lconst(T, q.c, i) * u^Int(j) * D(T, i, z) / z
    end
    false
end

function check_complex_dilog(T::Tower, q::DilogTerm)
    length(T.levels) == 1 && T.levels[1].kind === :log || return false
    C = ctype(T)
    (C === Q || real_param_field(C)) || return false
    v = frac(UPoly{C}(C[q.b, q.a]))
    v == T.levels[1].arg && !iszero(q.a * q.c + q.b) || return false
    pole = frac(UPoly{C}(C[-q.c, one(C)]))
    q.deriv == lconst(T, q.ρ, 1) * theta(T, 1) / liftto(T, pole, 1)
end

# Opposite Ei arguments with opposite or equal coefficients give sine or cosine integrals.
function complex_trigint_pair(T::Tower, q::SpecialTerm, r::SpecialTerm)
    C = ctype(T)
    i = levelof(T, q.deriv)
    is_complex_field(C) && 1 <= i <= length(T.levels) && T.levels[i].kind === :exp || return nothing
    u, z, rz = unlift(T, T.levels[i].arg), unlift(T, q.z), unlift(T, r.z)
    levelof(T, r.deriv) == i && levelof(T, u) == 0 || return nothing
    levelof(T, z) == 0 && levelof(T, rz) == 0 || return nothing
    q.fn === :Ei && r.fn === :Ei && iszero(q.p) && iszero(r.p) || return nothing
    z == -rz && conj0(T, z) == -z || return nothing
    conjugate_c = cconj_g(T.consts, q.c)
    kind = if q.c == -r.c && conjugate_c == -q.c
        :sin
    elseif q.c == r.c && conjugate_c == q.c
        :cos
    else
        return nothing
    end
    du = dx(u)
    iszero(du) && return nothing
    j = dconst_value(T, dx(z) / du)
    j === nothing && return nothing
    n = cinteger(j)
    n !== nothing && n > 0 || return nothing
    I = cimag(C)
    (kind, kind === :sin ? q.c * (I + I) : q.c + q.c,
     z * frac(UPoly{C}(C[-I])))
end

function complex_gaussian_term(bd::Builder, T::Tower, q::SpecialTerm)
    # (∫ e^(A z²) = √π/(2√A) erfi(√A z), √A complex: one form for either sign of A, erfi throughout complex mode)
    s = mk(bd, :sqrt, mk(bd, :+, cterm(bd, q.A), bd.lift(0im)))
    z = mk(bd, :*, s, tower_to_term(bd, T, q.z))
    # (a term type without erfi, SymEngine say, which then evaluates it and throws: erfi(w) = -i erf(i w))
    core = try
        mk(bd, :erfi, z)
    catch err
        (err isa MethodError && err.f === erfi) || err isa ArgumentError || rethrow()
        try
            mk(bd, :*, bd.lift(-im), mk(bd, :erf, mk(bd, :*, bd.lift(im), z)))
        catch err2
            (err2 isa MethodError && err2.f === erf) || err2 isa ArgumentError || rethrow()
            throw(RischNotImplemented("the symbolic frontend cannot represent the error function"))
        end
    end
    factor = mk(bd, :/, mk(bd, :sqrt, bd.lift(π)), mk(bd, :*, bd.lift(2), s))
    iszero(q.p) || (factor = mk(bd, :*, factor, mk(bd, :exp, cterm(bd, q.p))))
    isone(q.c) || (factor = mk(bd, :*, cterm(bd, q.c), factor))
    mk(bd, :*, factor, core)
end

function complex_algebraic_tower_term(bd::Builder, T::Tower, q)
    if q isa ExtQuadPair
        T2 = q.T2
        w = tower_to_term(bd, T2, q.W)
        ws = tower_to_term(bd, T2, change_constants(T2, T2, q.W, galois_d))
        return mk(bd, :+, mk(bd, :*, cterm(bd, q.a), mk(bd, :log, w)),
                  mk(bd, :*, cterm(bd, galois_d(q.a)), mk(bd, :log, ws)))
    elseif q isa TowerQuadLog
        r = mk(bd, :sqrt, bd.lift(q.d))
        u, v = tower_to_term(bd, T, q.U), tower_to_term(bd, T, q.V)
        rv = mk(bd, :*, r, v)
        ratio = mk(bd, :/, mk(bd, :+, u, rv), mk(bd, :+, u, mk(bd, :*, bd.lift(-1), rv)))
        return mk(bd, :*, cterm(bd, q.β), r, mk(bd, :log, ratio))
    end
    r = q.e == 1 ? bd.lift(1) : mk(bd, :sqrt, bd.lift(q.e))
    u = tower_to_term(bd, T, q.u)
    arg = q.inverted ? mk(bd, :/, u, r) : mk(bd, :*, r, u)
    mk(bd, :*, cterm(bd, q.c), r, mk(bd, :atan, arg))
end

function integrate_complex_tower_built(T::Tower, el, bd::Builder)
    L = length(T.levels)
    res = integrate_el(T, L, el)
    all(q -> q isa TowerRootSum || q isa BaseRootSum || q isa DilogTerm ||
             q isa Union{TowerQuadLog,TowerQuadAtan,ExtQuadPair} ||
             (q isa SpecialTerm && q.fn in (:erf, :erfi, :Ei)), res.quads) || throw(RischNotImplemented(
        "complex-variable output for this tower's special functions or algebraic real forms is not yet implemented"))
    for q in res.quads
        if q isa SpecialTerm
            valid = q.fn === :Ei ? check_complex_ei(T, q) : check_complex_gaussian(T, q)
            valid || throw(RischNotImplemented("complex special-function term is not yet branch-audited"))
            continue
        elseif q isa DilogTerm
            check_complex_dilog(T, q) || throw(RischNotImplemented(
                "complex dilogarithm term is not yet branch-audited"))
            continue
        elseif q isa Union{TowerQuadLog,TowerQuadAtan,ExtQuadPair}
            continue
        end
        d = if q isa TowerRootSum
            K = T.Ts[q.i]
            m = UPoly{K}(K[lconst(T, c, q.i - 1) for c in q.mq.c])
            tower_rootsum_derivative(T, q.i, m, q.mq, q.W)
        else
            rootsum_derivative(q.rs)
        end
        d == q.deriv || throw(RischError("internal check failed: complex tower RootSum derivative"))
    end
    check_tower_exact(T, L, res, el) || throw(RischError(
        "internal check failed: derivative of the complex tower result differs from the integrand"))
    Base.ScopedValues.with(COMPLEX_OUT => true) do
        algebraic = Any[complex_algebraic_tower_term(bd, T, q) for q in res.quads
                        if q isa Union{TowerQuadLog,TowerQuadAtan,ExtQuadPair}]
        elementary = to_term(bd, T, ElemIntegral(res.v, res.logs, res.atans, Any[]))
        isempty(algebraic) || (elementary = mk(bd, :+, elementary, algebraic...))
        specials = Any[complex_gaussian_term(bd, T, q) for q in res.quads
                       if q isa SpecialTerm && q.fn !== :Ei &&
                          cconj_g(T.consts, q.A) == q.A]
        isempty(specials) || (elementary = mk(bd, :+, elementary, specials...))
        sums = Any[complex_tower_rootsum(bd, T, q) for q in res.quads if q isa Union{TowerRootSum,BaseRootSum}]
        paired = Set{Int}()
        for (i, q) in enumerate(res.quads)
            i in paired && continue
            if q isa SpecialTerm && q.fn !== :Ei && cconj_g(T.consts, q.A) != q.A
                gaussian(s) = ComplexGaussianTerm(cterm(bd, s.c), cterm(bd, s.p), cterm(bd, s.A),
                                                  tower_to_term(bd, T, s.z), string(bd.x))
                match = findfirst(eachindex(res.quads)) do j
                    r = res.quads[j]
                    j != i && !(j in paired) && r isa SpecialTerm && r.fn !== :Ei &&
                        r.A == cconj_g(T.consts, q.A) && r.c == cconj_g(T.consts, q.c) &&
                        r.p == cconj_g(T.consts, q.p) && r.z == q.z
                end
                if match === nothing
                    push!(sums, gaussian(q))
                else
                    push!(paired, match)
                    push!(sums, ComplexGaussianPair(gaussian(q), gaussian(res.quads[match]), string(bd.x)))
                end
            elseif q isa SpecialTerm && q.fn === :Ei
                match = nothing
                for j in eachindex(res.quads)
                    (j == i || j in paired || !(res.quads[j] isa SpecialTerm)) && continue
                    match = complex_trigint_pair(T, q, res.quads[j])
                    if match === nothing
                        reverse_match = complex_trigint_pair(T, res.quads[j], q)
                        reverse_match === nothing && continue
                        match = reverse_match
                    end
                    push!(paired, j)
                    break
                end
                if match !== nothing
                    kind, c, arg = match
                    ctor = kind === :sin ? ComplexSinintTerm : ComplexCosintTerm
                    push!(sums, ctor(cterm(bd, c), tower_to_term(bd, T, arg), string(bd.x)))
                    continue
                end
                push!(sums, ComplexEiTerm(cterm(bd, q.c), cterm(bd, q.p),
                                          tower_to_term(bd, T, q.z), string(bd.x)))
            elseif q isa DilogTerm
                v = frac(UPoly{ctype(T)}(ctype(T)[q.b, q.a]))
                push!(sums, ComplexDilogTerm(cterm(bd, q.ρ), frac_term(bd, v),
                                             cterm(bd, q.a * q.c + q.b), string(bd.x)))
            end
        end
        isempty(sums) && return elementary
        ComplexIntegralWithRootSums(elementary, sums, string(bd.x))
    end
end

function complex_tower_rootsum(bd::Builder, T::Tower, q::Union{TowerRootSum,BaseRootSum})
    C = ctype(T)
    if q isa TowerRootSum
        m, W = q.mq, q.W
        K = T.Ts[q.i]
        coeffs = Any[tower_to_term(bd, T, frac(UPoly{K}(
            K[j <= length(w.c) ? w.c[j] : zero(K) for w in W])))
            for j in 1:degree(m)]
    else
        m, W = q.rs.poly, q.rs.W
        xp = xpoly(C)
        coeffs = Any[poly_term(bd, sum((j <= length(W[k].c) ?
            scale(W[k].c[j], xp^(k - 1)) : zero(UPoly{C})) for k in eachindex(W)))
            for j in 1:degree(m)]
    end
    ComplexTowerRootSum(Any[cterm(bd, c) for c in m.c], coeffs, string(bd.x))
end
