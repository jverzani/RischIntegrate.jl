# ---------------------------------------------------------------------------
# domain = :complex, inverse functions and exponential/logarithmic substitutions:
#   integrate_complex_inverse_parts            products with atan, asin, acos of rational arguments, by parts
#   integrate_complex_exp_atan_radical         exp(atan(u)) with a rational quadratic-radical multiplier
#   integrate_complex_inverse_exp_substitution inverse functions of affine radicals or exponentials
#   integrate_complex_ei_substitution          Ei by substitution
#   integrate_complex_log_exp                  log(exp(u)), its locally constant branch correction kept
# ---------------------------------------------------------------------------
function integrate_complex_inverse_parts(f, x; build = nothing, lift = nothing, verify::Bool = true)
    xk = string(x)
    bd = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    fs = product_factors!(Any[], f, 1)
    arcs = findall(((t, e),) -> e > 0 && isnode(t) &&
                   opname(operation(t)) in (:atan, :asin, :acos, :acot, :asec, :acsc) &&
                   length(arguments(t)) == 1, fs)
    length(arcs) == 1 || return nothing
    j = only(arcs)
    arc, k = fs[j]
    1 <= k <= 3 || return nothing
    u = only(arguments(arc))
    complex_rational_input(u) && depends_on(u, xk) || return nothing
    T, v = try
        build_tower(u, xk)
    catch err
        err isa RischNotImplemented || rethrow()
        return nothing
    end
    isempty(T.levels) && !iszero(dx(v)) || return nothing
    rest = Any[e == 1 ? t : mk(bd, :^, t, bd.lift(e)) for (i, (t, e)) in enumerate(fs) if i != j]
    A = isempty(rest) ? bd.lift(1) : length(rest) == 1 ? only(rest) : mk(bd, :*, rest...)
    has_op_in(A, INV_FNS) && return nothing
    du = term_deriv(bd, u, xk)
    du === nothing && return nothing
    name = opname(operation(arc))
    u2 = mk(bd, :^, u, bd.lift(2))
    denom = name in (:atan, :acot) ? mk(bd, :+, bd.lift(1), u2) :
            mk(bd, :sqrt, mk(bd, :+, bd.lift(1), mk(bd, :*, bd.lift(-1), u2)))
    if name in (:asec, :acsc)
        k == 1 || return nothing
        T, ratio = try
            build_tower(mk(bd, :/, A, du), xk)
        catch err
            err isa RischNotImplemented || rethrow()
            return nothing
        end
        c = isempty(T.levels) ? const_value(T, ratio) : nothing
        c === nothing && return nothing
        b = Builder(bd.build, bd.lift, x, T.consts)
        root = mk(bd, :sqrt, mk(bd, :+, bd.lift(1),
                   mk(bd, :*, bd.lift(-1), mk(bd, :/, bd.lift(1), u2))))
        logterm = mk(bd, :log, mk(bd, :*, u, mk(bd, :+, bd.lift(1), root)))
        return mk(bd, :*, cterm(b, c), mk(bd, :+, mk(bd, :*, u, arc),
                  mk(bd, :*, bd.lift(name === :asec ? -1 : 1), logterm)))
    end
    dL = mk(bd, :/, name in (:acos, :acot) ? mk(bd, :*, bd.lift(-1), du) : du, denom)
    if name in (:atan, :acot)
        T, ratio = try
            build_tower(mk(bd, :/, A, dL), xk)
        catch err
            err isa RischNotImplemented || rethrow()
            (nothing, nothing)
        end
        c = T === nothing || !isempty(T.levels) ? nothing : const_value(T, ratio)
        if c !== nothing
            b = Builder(bd.build, bd.lift, x, T.consts)
            return mk(bd, :*, cterm(b, c / cfromQ(ctype(T), Q(k+1))),
                      mk(bd, :^, arc, bd.lift(k+1)))
        end
    end

    function integrate_piece(a)
        try
            F = risch_integrate(a, x; build = bd.build, lift = bd.lift, verify = verify)
            F isa Union{IntegralWithRootSums,ComplexIntegralWithRootSums} ? nothing : F
        catch err
            (err isa RischNotImplemented || err isa NotElementary) || rethrow()
            nothing
        end
    end
    function parts(a, power)
        power == 0 && return integrate_piece(a)
        q = nothing
        if name === :atan && power > 1
            # A = c*u*u' allows a primitive divisible by 1+u², reducing the next integral.
            T, ratio = try
                build_tower(mk(bd, :/, a, mk(bd, :*, u, du)), xk)
            catch err
                (err isa RischNotImplemented || err isa RischError) || rethrow()
                (nothing, nothing)
            end
            if T !== nothing && isempty(T.levels) && !iszero(ratio) &&
               degree(ratio.num) <= 0 && degree(ratio.den) <= 0
                b = Builder(bd.build, bd.lift, x, T.consts)
                c = frac_term(b, ratio)
                q = mk(bd, :*, bd.lift(1//2), c, denom)
            end
        end
        q === nothing && (q = integrate_piece(a))
        q === nothing && return nothing
        power > 1 && has_op_in(q, INV_FNS) && return nothing
        next = mk(bd, :*, bd.lift(power), q, dL)
        h = parts(next, power - 1)
        h === nothing && return nothing
        lp = power == 1 ? arc : mk(bd, :^, arc, bd.lift(power))
        mk(bd, :+, mk(bd, :*, q, lp), mk(bd, :*, bd.lift(-1), h))
    end
    parts(A, k)
end

function integrate_complex_exp_atan_radical(f, x; build = nothing, lift = nothing)
    xk = string(x)
    bd = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    fs = product_factors!(Any[], f, 1)
    indices = findall(((t, e),) -> e == 1 && (a = exp_arg(t); a !== nothing && isnode(a) &&
                      opname(operation(a)) === :atan && length(arguments(a)) == 1), fs)
    length(indices) == 1 || return nothing
    j = only(indices)
    exponential = fs[j][1]
    u = only(arguments(exp_arg(exponential)))
    complex_rational_input(u) || return nothing
    v = radicand_element(u, xk)
    v === nothing && return nothing
    q = one(v) + v^2
    radicals = collect_radicals(f, xk)
    isempty(radicals) && return nothing
    all(((e, r),) -> isinteger(2e) && abs(2e) <= 100 && radicand_element(r, xk) == q,
        radicals) || return nothing
    radicand = radicals[1][2]
    rest = Any[e == 1 ? t : mk(bd, :^, t, bd.lift(e)) for (i, (t, e)) in enumerate(fs) if i != j]
    A = isempty(rest) ? bd.lift(1) : length(rest) == 1 ? only(rest) : mk(bd, :*, rest...)
    coeff = try
        parse_hyp(A, xk, q, (r, e) -> r == q && isinteger(2e) ? Int(2e) : nothing)
    catch err
        err isa RischNotImplemented || rethrow()
        return nothing
    end
    T, _ = build_tower(u, xk)
    isempty(T.levels) && ctype(T) === Q || return nothing
    a = dx(v) / q
    r0 = rde(T, 0, a, coeff.p)
    r1 = rde(T, 0, a + dx(q)/(2*q), coeff.q)
    (r0 === nothing || r1 === nothing) && return nothing
    (dx(r0) + a*r0 == coeff.p &&
     dx(r1) + (a + dx(q)/(2*q))*r1 == coeff.q) ||
        throw(RischError("internal check failed: complex exponential inverse-trig derivative"))
    b = Builder(bd.build, bd.lift, x, T.consts)
    rational = frac_term(b, r0)
    radical = mk(bd, :*, frac_term(b, r1), mk(bd, :sqrt, radicand))
    mk(bd, :*, exponential, mk(bd, :+, rational, radical))
end

function integrate_complex_inverse_exp_substitution(f, x; build = nothing, lift = nothing, verify::Bool = true)
    xk = string(x)
    candidates = Any[]
    function find_candidates(t)
        isnode(t) || return
        args = arguments(t)
        if opname(operation(t)) in (:atan, :asin, :acos, :acot, :asec, :acsc) && length(args) == 1
            u = exp_arg(args[1])
            u === nothing || push!(candidates, args[1])
        end
        foreach(find_candidates, args)
    end
    find_candidates(f)
    isempty(candidates) && return nothing
    bd = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    leaves = Dict{String,Any}()
    collect_leaves!(leaves, f)
    for exponential in unique(candidates)
        u = exp_arg(exponential)
        complex_rational_input(u) || continue
        T, v = build_tower(u, xk)
        isempty(T.levels) && (ctype(T) === Q || real_param_field(ctype(T))) &&
            isone(v.den) && degree(v.num) == 1 || continue
        c = cterm(Builder(expr_build, identity, Symbol(xk), T.consts), v.num.c[2])
        t = gensym(:exponential)
        function transform(v)
            string(v) == string(exponential) && return t
            exponent = exp_arg(v)
            if exponent !== nothing && complex_rational_input(exponent)
                w = try
                    parse_tower(exponent, T)
                catch err
                    err isa RischNotImplemented || rethrow()
                    nothing
                end
                if w !== nothing
                    ratio = const_value(T, w / parse_tower(u, T))
                    k = ratio === nothing ? nothing : cinteger(ratio)
                    k !== nothing && abs(k) <= 8 && return Expr(:call, :^, t, Int(k))
                end
            end
            isnode(v) || return string(v) == xk ? nothing : term_to_expr(v)
            args = Any[transform(a) for a in arguments(v)]
            any(isnothing, args) ? nothing : Expr(:call, opname(operation(v)), args...)
        end
        g = transform(f)
        g === nothing && continue
        g = :($g / ($c * $t))
        result = try
            risch_integrate(g, t; build = expr_build, lift = identity, verify = verify)
        catch err
            (err isa RischNotImplemented || err isa NotElementary) || rethrow()
            nothing
        end
        (result === nothing || result isa ComplexIntegralWithRootSums) && continue
        function back(v)
            v === t && return exponential
            v isa Number && return bd.lift(v)
            if v isa Symbol
                return get(leaves, string(v), v)
            end
            isnode(v) ? term_rebuild(bd, v, Any[back(a) for a in arguments(v)]) : v
        end
        return back(result)
    end
    nothing
end

function integrate_complex_ei_substitution(f, x; build = nothing, lift = nothing)
    xk = string(x)
    bd = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    parts = complex_substitution_factor(f, bd, xk)
    (parts === nothing || parts[2] === nothing || !parts[5]) && return nothing
    a, _, _, u, _ = parts
    complex_rational_input(a) && complex_rational_input(u) || return nothing
    factors = product_factors!(Any[], a, 1)
    for (z, e) in factors
        e < 0 && depends_on(z, xk) && complex_rational_input(z) || continue
        dz = term_deriv(bd, z, xk)
        dz === nothing && continue
        T = try
            first(build_tower(Expr(:call, :+, a, u, z, dz), xk; minimize = false))
        catch err
            err isa RischNotImplemented || rethrow()
            continue
        end
        C = ctype(T)
        isempty(T.levels) && (C === Q || real_param_field(C)) || continue
        aa, uu, zz, dd = map(t -> parse_tower(t, T), (a, u, z, dz))
        (iszero(zz) || iszero(dd)) && continue
        shift = const_value(T, zz - uu)
        c = const_value(T, aa * zz / dd)
        (shift === nothing || c === nothing) && continue
        out = Builder(bd.build, bd.lift, x, T.consts)
        rs = ComplexEiTerm(cterm(out, c), cterm(out, -shift), z, xk)
        return ComplexIntegralWithRootSums(bd.lift(0), Any[rs], xk)
    end
    nothing
end

# log(exp(u)) - u is locally constant, but not generally zero.
function integrate_complex_log_exp(f, x; build = nothing, lift = nothing, verify::Bool = true)
    isnode(f) && opname(operation(f)) === :log && length(arguments(f)) == 1 || return nothing
    u = exp_arg(only(arguments(f)))
    u === nothing && return nothing
    bd = Builder(build === nothing ? (f isa Expr && x isa Symbol ? expr_build : auto_build(f, x)) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    G = try
        risch_integrate(u, x; build = bd.build, lift = bd.lift, verify = verify)
    catch err
        (err isa RischNotImplemented || err isa NotElementary) || rethrow()
        return nothing
    end
    G isa Union{IntegralWithRootSums,ComplexIntegralWithRootSums} && return nothing
    correction = mk(bd, :*, x, mk(bd, :+, f, mk(bd, :*, bd.lift(-1), u)))
    mk(bd, :+, G, correction)
end
