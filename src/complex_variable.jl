# ---------------------------------------------------------------------------
# domain = :complex, the entry: integrate_complex_variable tries the routes of complex_radicals.jl,
# complex_rational.jl, complex_elementary.jl and complex_towers.jl in turn (inputs classified by the predicates
# below), then term by term for a sum. The answer is checked in complex_check.jl and tidied in complex_output.jl.
# ---------------------------------------------------------------------------
# Do not send unsupported inputs through real-variable fallbacks, whose branch identities may not hold in ℂ.
function complex_rational_input(t)
    # (the imaginary unit however the term type writes it, SymJ's (-1)^(1/2) or sqrt(-1): a constant, not a radical)
    is_imag_unit(t) && return true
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
    # (i allowed: the constants are then ℚ(i) or ℚ(i)(t₁, …), complex mode takes no real part)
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
            return isempty(T.levels) && complex_param_field(ctype(T))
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

function integrate_complex_variable(f, x; build = nothing, lift = nothing, verify::Bool = true)
    check_leaves(f, string(x))
    if !complex_rational_input(f)
        # (powers: P(x) (a + b x)^p, constant P included; √q^(±1) times rational functions, the bare √q included)
        F = integrate_complex_affine_polynomial(f, x; build = build, lift = lift)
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
    (isempty(T.levels) && complex_param_field(ctype(T))) || throw(RischNotImplemented(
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
