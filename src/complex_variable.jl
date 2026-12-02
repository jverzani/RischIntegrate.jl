# Do not send unsupported inputs through real-variable fallbacks, whose branch identities may not hold in ℂ.
function complex_rational_input(t)
    if safe_iscall(t) && !isempty(arguments(t))
        n, args = opname(operation(t)), arguments(t)
        if n === :^
            length(args) == 2 || return false
            p = leaf_rational(args[2])
            return p !== nothing && isinteger(p) && complex_rational_input(args[1])
        end
        n in (:+, :-, :*, :/, :inv) || return false
        return all(complex_rational_input, args)
    end
    has_imag_unit(t) && return false
    z = leaf_gaussian(t)
    z === nothing || return iszero(imag(z))
    true
end

# These operations are single-valued meromorphic functions of their arguments. Rational
# arguments keep tower parsing from needing branch-sensitive logarithmic identities.
function complex_tower_input(t, xk::String)
    if safe_iscall(t) && !isempty(arguments(t))
        args = arguments(t)
        ex = exp_arg(t)
        n = opname(operation(t))
        if ex !== nothing || (n in (:sin, :cos, :tan, :cot, :sec, :csc,
                                   :sinh, :cosh, :tanh, :coth, :sech, :csch) && length(args) == 1)
            u = ex === nothing ? args[1] : ex
            complex_rational_input(u) || return false
            T, _ = build_tower(u, xk)
            return isempty(T.levels) && (ctype(T) === Q || real_param_field(ctype(T)))
        elseif n === :^ && length(args) == 2
            p = leaf_rational(args[2])
            return p !== nothing && isinteger(p) && complex_tower_input(args[1], xk)
        elseif n in (:+, :-, :*, :/, :inv)
            return all(a -> complex_tower_input(a, xk), args)
        end
        return false
    end
    complex_rational_input(t)
end

# Permit rational expressions in logarithms, provided log relations are checked while parsing.
function complex_log_tower_input(t, xk::String)
    haslog = Ref(false)
    function valid(t)
        if safe_iscall(t) && !isempty(arguments(t))
            n, args = opname(operation(t)), arguments(t)
            if n === :log && length(args) == 1
                u = args[1]
                has_x(u, xk) || return false
                haslog[] = true
                return valid(u)
            elseif n === :^ && length(args) == 2
                p = leaf_rational(args[2])
                return p !== nothing && isinteger(p) && valid(args[1])
            elseif n in (:+, :-, :*, :/, :inv)
                return all(valid, args)
            end
            return false
        end
        complex_rational_input(t)
    end
    valid(t) && haslog[]
end

# Meromorphic functions have rational arguments; logarithms may contain their
# rational combinations, with dependent log relations checked by make_log.
function complex_mixed_tower_input(t, xk::String)
    if safe_iscall(t) && !isempty(arguments(t))
        n, args = opname(operation(t)), arguments(t)
        if n === :log && length(args) == 1
            return has_x(args[1], xk) && complex_tower_input(args[1], xk)
        elseif n === :^ && length(args) == 2 && exp_arg(t) === nothing
            p = leaf_rational(args[2])
            return p !== nothing && isinteger(p) && complex_mixed_tower_input(args[1], xk)
        elseif n in (:+, :-, :*, :/, :inv)
            return all(a -> complex_mixed_tower_input(a, xk), args)
        end
        return complex_tower_input(t, xk)
    end
    complex_rational_input(t)
end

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
`diff(F, x)` returns the original integrand in its frontend representation. Differentiation
with respect to parameters is not supported. Use [`rename_parameters`](@ref) or
[`specialize_parameters`](@ref) for expression input, or `SymEngine.subs` for SymEngine input,
to rename parameters or specialize them to exact rational values.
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

struct ScaledComplexRootSum
    factor::Any
    rootsum::Any
    var::String
end

function complex_integral_derivative(F::ComplexIntegralWithRootSums, x)
    string(x) == F.var || throw(RischNotImplemented(
        "differentiation of a complex RootSum with respect to parameters is not implemented"))
    F.integrand === nothing && throw(RischError("complex RootSum has no stored integrand"))
    F.integrand isa Expr ? deepcopy(F.integrand) : F.integrand
end
Base.diff(F::ComplexIntegralWithRootSums, x::Symbol) = complex_integral_derivative(F, x)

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
variable. For SymEngine answers use `SymEngine.subs` with symbolic parameter pairs.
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
complex_rename_rootsum(rs::ComplexDilogTerm, rename) =
    ComplexDilogTerm(rename(rs.c), rename(rs.v), rename(rs.k), rs.var)
complex_rename_rootsum(rs::ScaledComplexRootSum, rename) =
    ScaledComplexRootSum(rename(rs.factor), complex_rename_rootsum(rs.rootsum, rename), rs.var)

function Base.show(io::IO, rs::QuadraticPoleRootSum)
    print(io, "QuadraticPoleRootSum(den=", rs.den, ", residue=", rs.residue,
          ", q=", rs.q, ", sqrt=", rs.radicand, ")")
end

function Base.show(io::IO, rs::ComplexRationalPoleRootSum)
    print(io, "ComplexRationalPoleRootSum(den=", rs.den, ", residue=", rs.residue, ")")
end

function Base.show(io::IO, rs::ComplexTowerRootSum)
    print(io, "ComplexTowerRootSum(poly=", rs.poly, ", coeffs=", rs.coeffs, ")")
end

Base.show(io::IO, rs::ComplexEiTerm) =
    print(io, "(", rs.c, ")*exp(", rs.p, ")*expinti(", rs.arg, ")")
Base.show(io::IO, rs::ComplexGaussianTerm) =
    print(io, "(", rs.c, ")*exp(", rs.p, ")*sqrt(π)/(2*sqrt(-(", rs.A,
          ")))*erf(sqrt(-(", rs.A, "))*(", rs.arg, "))")
function Base.show(io::IO, rs::ComplexGaussianPair)
    show(io, rs.first)
    print(io, " + ")
    show(io, rs.second)
end
Base.show(io::IO, rs::ComplexSinintTerm) =
    print(io, "(", rs.c, ")*sinint(", rs.arg, ")")
Base.show(io::IO, rs::ComplexCosintTerm) =
    print(io, "(", rs.c, ")*cosint(", rs.arg, ")")
Base.show(io::IO, rs::ComplexDilogTerm) =
    print(io, "(", rs.c, ")*(log(", rs.v, ")*log(1-(", rs.v, ")/(", rs.k,
          "))+li2((", rs.v, ")/(", rs.k, ")))")

function Base.show(io::IO, rs::ScaledComplexRootSum)
    print(io, "(", rs.factor, ") * ")
    show(io, rs.rootsum)
end

function Base.show(io::IO, F::ComplexIntegralWithRootSums)
    print(io, F.elementary)
    for rs in F.rootsums
        print(io, " + ")
        show(io, rs)
    end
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
    s = sqrt(-A)
    term_value(rs.c, rs.var, z) * exp(term_value(rs.p, rs.var, z)) *
        sqrt(π) / (2s) * erf(s * term_value(rs.arg, rs.var, z))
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
    # In the right half-plane Ci(z) = -(E1(iz) + E1(-iz))/2.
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

function integrate_complex_sum(f, x; build = nothing, lift = nothing, verify::Bool = true)
    terms = explicit_additive_terms!(Tuple{Any,Int}[], f, 1)
    length(terms) >= 2 || return nothing
    bd = Builder(build === nothing ? auto_build(f, x) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x)
    elementary, sums = Any[], Any[]
    answers = integrate_additive_terms(terms, x; build = bd.build, lift = bd.lift, verify = verify)
    for (F, sign) in answers
        part, rootsums = answer_parts(F)
        push!(elementary, sign == 1 ? part : mk(bd, :*, bd.lift(-1), part))
        append!(sums, sign == 1 ? rootsums :
                Any[ScaledComplexRootSum(bd.lift(-1), rs, string(x)) for rs in rootsums])
    end
    result = mk(bd, :+, elementary...)
    isempty(sums) ? result : ComplexIntegralWithRootSums(result, sums, string(x))
end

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

function integrate_complex_variable(f, x; build = nothing, lift = nothing, verify::Bool = true)
    check_leaves(f, string(x))
    if !complex_rational_input(f)
        F = integrate_complex_affine_power(f, x; build = build, lift = lift)
        F === nothing && (F = integrate_complex_affine_polynomial(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_quadratic_sqrt(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_quadratic_rational(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_quadratic_field(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_derivative_power(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_nested_radical(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_nested_radical_quotient(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_function_radicals(f, x; build = build, lift = lift, verify = verify))
        F === nothing && (F = integrate_complex_inverse_parts(f, x; build = build, lift = lift, verify = verify))
        F === nothing && (F = integrate_complex_exp_atan_radical(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_inverse_exp_substitution(f, x; build = build, lift = lift, verify = verify))
        F === nothing && (F = integrate_complex_power_rde(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_ei_substitution(f, x; build = build, lift = lift))
        F === nothing && (F = integrate_complex_log_exp(f, x; build = build, lift = lift, verify = verify))
        if F === nothing && (complex_tower_input(f, string(x)) ||
                             complex_log_tower_input(f, string(x)) ||
                             complex_mixed_tower_input(f, string(x)))
            F = try
                integrate_complex_tower(f, x; build = build, lift = lift, verify = verify)
            catch err
                err isa RischNotImplemented || rethrow()
                G = integrate_complex_sum(f, x; build = build, lift = lift, verify = verify)
                G === nothing && rethrow()
                G
            end
        end
        F === nothing && (F = integrate_complex_sum(f, x; build = build, lift = lift, verify = verify))
        F === nothing && throw(RischNotImplemented(
            "complex-variable integration does not support this input; see the documented rational, radical and tower routes"))
        return F
    end
    T, el = build_tower(f, string(x))
    (isempty(T.levels) && (ctype(T) === Q || real_param_field(ctype(T)))) || throw(RischNotImplemented(
        "complex-variable integration requires a rational function over a real parameter field"))
    bd = Builder(build === nothing ? auto_build(f, x) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x, T.consts)
    integrate_built(T, el, bd, verify)
end

function integrate_complex_tower(f, x; build = nothing, lift = nothing, verify::Bool = true)
    T, el = Base.ScopedValues.with(() -> build_tower(f, string(x)), PRESERVE_INPUT_LOGS => true)
    all(lv -> lv.kind in (:exp, :log), T.levels) || throw(RischNotImplemented(
        "complex-variable integration of this tower is not yet implemented"))
    all(g -> g.kind in (:sym, :exp, :expi), T.consts) || throw(RischNotImplemented(
        "complex-variable integration of these tower constants is not yet implemented"))
    C = ctype(T)
    (C === Q || C === QI || (is_tfield(C) && cbase(C) in (Q, QI))) ||
        throw(RischNotImplemented("complex-variable integration of this constant field is not yet implemented"))
    bd = Builder(build === nothing ? auto_build(f, x) : build,
                 lift === nothing ? auto_lift(f, x) : lift, x, T.consts)
    integrate_built(T, el, bd, verify; complex_tower = true)
end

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
    s = mk(bd, :sqrt, mk(bd, :+, cterm(bd, -q.A), bd.lift(0im)))
    z = mk(bd, :*, s, tower_to_term(bd, T, q.z))
    core = try
        mk(bd, :erf, z)
    catch err
        err isa MethodError && err.f === erf || rethrow()
        throw(RischNotImplemented("the symbolic frontend cannot represent the complex error function"))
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
