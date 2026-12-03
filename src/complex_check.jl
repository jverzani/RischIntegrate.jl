# ---------------------------------------------------------------------------
# The answer check of `domain = :complex`: F′ = f numerically, as a holomorphic derivative. Real mode checks every
# answer by differentiation; several complex routes build their answers by construction only, so the result of
# every complex call is checked here (with `verify`). At points z off the real axis, with the parameters at generic
# real values, the central differences with steps h and i h are compared: when they disagree the point is on or
# near a branch cut of F and is skipped; otherwise both must equal f(z). Two usable points at least, else refused.
# ---------------------------------------------------------------------------
const COMPLEX_CHECK_POINTS = (0.37 + 0.21im, -1.13 + 0.59im, 0.83 - 1.41im, -0.47 - 0.93im, 1.71 + 0.12im,
                              0.09 + 2.3im, -2.2 - 0.3im, 0.6 + 0.8im)

# special functions whose Julia methods are real-only or have another branch: their complex versions
complex_check_fn(n::Symbol) = n === :expinti ? complex_ei : n === :sinint ? complex_sinint :
                              n === :cosint ? complex_cosint :
                              n === :sinhint ? (z -> -im * complex_sinint(im * z)) :
                              n === :coshint ? (z -> complex_cosint(im * z) - im * π / 2) : nothing

# t at x = z (ComplexF64), parameters from LEAF_VALUES
function complex_check_value(t, xk::String, z)
    if safe_iscall(t) && !isempty(arguments(t))
        vs = ComplexF64[complex_check_value(s, xk, z) for s in arguments(t)]
        g = complex_check_fn(opname(operation(t)))
        return ComplexF64(g === nothing ? op_function(t)(vs...) : g(vs...))
    end
    term_value(t, xk, z)
end

# the parameters of f (leaves other than x and constants), each at a generic real value
function complex_check_params(f, xk::String)
    names = String[]
    function walk(t)
        if safe_iscall(t) && !isempty(arguments(t))
            foreach(walk, arguments(t))
        else
            s = string(t)
            (s != xk && leaf_rational(t) === nothing && leaf_gaussian(t) === nothing && !is_e_const(t) &&
             !is_imag_unit(t) && !(s in ("pi", "π")) && !(s in names)) && push!(names, s)
        end
    end
    walk(f)
    sort!(names)
    Dict{String,ComplexF64}(n => ComplexF64(0.7 + 0.37k) for (k, n) in enumerate(names))
end

# true when F′ = f at two usable points or more (see the header)
function complex_answer_ok(f, F, xk::String)
    pv = complex_check_params(f, xk)
    Base.ScopedValues.with(LEAF_VALUES => pv) do
        val(z) = F isa ComplexIntegralWithRootSums ? F(z) : complex_check_value(F, xk, z)
        good = 0
        for z in COMPLEX_CHECK_POINTS
            r = try
                fv = complex_check_value(f, xk, z)
                d1 = (val(z + 1e-5) - val(z - 1e-5)) / 2e-5
                di = (val(z + 1e-5im) - val(z - 1e-5im)) / 2e-5im
                all(isfinite, (fv, d1, di)) || continue
                sc = max(1.0, abs(fv))
                abs(d1 - di) > 1e-5 * sc && continue        # (a cut of F near z)
                abs(d1 - fv) <= 1e-5 * sc
            catch err
                (err isa InterruptException || err isa TimedOut) && rethrow()
                continue
            end
            r || return false
            good += 1
        end
        good >= 2
    end
end
