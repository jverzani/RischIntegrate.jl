# ---------------------------------------------------------------------------
# Output of `domain = :complex`:
#  * `complex_real_first`: for integrands without i, the real-mode answer when it is elementary (or has erf, erfi,
#    ₂F₁) and passes the holomorphic check at every sign pattern of the parameters: ∫ 1/(x⁴ + 1) with logarithms
#    and atan, not a RootSum object; ∫ eˣ sin x as eˣ (sin x - cos x)/2; ∫ 1/(x² + a) as atan(x/√a)/√a. Real mode runs on Expr in a :real scope of its own and the answer is rebuilt in the
#    caller's term type outside it, so the caller's build and lift only see :complex;
#  * a tidy pass on Expr answers, which the complex routes build by hand: zero terms and unit factors dropped,
#    sqrt(1), exp(0), t^1 and sums of numbers folded (a complex zero beside a symbol kept: it makes √(a + 0im)
#    evaluate at a < 0), A (1/A) and A/A cancelled; √c and
#    log c of a negative literal as i √(-c) and log(-c) + iπ, so that the answer evaluates in Julia (sqrt(-1) throws).
# ---------------------------------------------------------------------------
# an Expr answer with (0 + 0im) added to the argument of sqrt, log, a non-integer power and the inverse functions
# wherever it has a parameter (a leaf other than x and constants)
const CZ_OPS = (:sqrt, :log, :asin, :acos, :atanh, :acosh, :acoth, :asec, :acsc)
function complex_zero_args(t, xk::String)
    t isa Expr && t.head === :call || return t
    as = Any[complex_zero_args(a, xk) for a in t.args[2:end]]
    op = t.args[1]
    haspar(u) = u isa Symbol ? !(string(u) in (xk, "π", "pi", "ℯ", "im")) :
                u isa Expr ? any(haspar, u.head === :call ? u.args[2:end] : u.args) : false
    cz(u) = Expr(:call, :+, u, Complex(0, 0))
    if op in CZ_OPS && length(as) == 1 && haspar(as[1])
        as[1] = cz(as[1])
    elseif op === :^ && length(as) == 2 && !(as[2] isa Integer) && !(as[2] isa Rational && isone(denominator(as[2]))) &&
           haspar(as[1])
        as[1] = cz(as[1])
    end
    Expr(:call, op, as...)
end

has_log_of_exp(t) = safe_iscall(t) && !isempty(arguments(t)) &&
    ((opname(operation(t)) === :log && has_op(arguments(t)[1], :exp)) || any(has_log_of_exp, arguments(t)))

# the real-mode answer of f when it is a term (no RootSum), else nothing. Real mode runs on Expr with the package's
# own builder, in a :real scope of its own, and the answer is rebuilt in the caller's term type outside it: the
# caller's build and lift only ever see :complex (the domain of nested calls is the outer one's)
# (off: the complex routes only, as the tests of those routes run them)
const REAL_FIRST = Ref(true)
function complex_real_first(f, x; build, lift, verify::Bool, fallback::Bool = false,
                            saw_special::Union{Nothing,Base.RefValue{Bool}} = nothing,
                            saw_nonelem::Union{Nothing,Base.RefValue{Any}} = nothing)
    # (parameters allowed: real mode chooses forms by their signs, erfi(√a x) for a > 0 or atan vs atanh, where complex
    # mode answers for every real value at once, so the answer is checked as a holomorphic antiderivative at several
    # sign patterns of the parameters below, and refused when one fails; 2026-12-06: real mode's answers pass that
    # check for 2320 of the 2990 sample's 2416 it verifies, against 942 for the complex routes)
    # (nor with a logarithm of an exponential: real mode writes log(exp(u)) as u, which holds while |Im u| < π only, and
    # complex mode keeps written logarithms with their locally constant correction, x (log(exp(u)) - u); a jump far out,
    # log(exp(sin(log x))), escapes the check below)
    REAL_FIRST[] || return nothing
    has_log_of_exp(f) && return nothing
    # (nor with i, unless `fallback`: real mode integrates over ℚ(i) and takes real and imaginary parts, ½ log(1 + x²) +
    # i atan x for 1/(x - i), where complex mode writes log(x - i); with `fallback`, after the complex routes refused,
    # real mode's answer checked like the others, risch_integrate.jl)
    has_imag_unit(f) && !fallback && return nothing
    # (Expr input with the caller's own build: integrate_rewritten_expr returns an Expr answer as it is, which would
    # skip that build)
    (f isa Expr && build !== nothing && build !== expr_build) && return nothing
    real_answer(fe, xs) = try
        F = real_first_timed() do
            Base.ScopedValues.with(CALL_DOMAIN => :real, REAL_FIRST_CALL => true) do
                risch_integrate(fe, xs; build = expr_build, lift = identity, verify = verify)
            end
        end
        F === nothing && return nothing
        # (radicals of u² - 1 for acosh(u) as √(u - 1) √(u + 1), step AB, as the outermost real call writes them: Julia's
        # acosh(u) has those branches, and √(u² - 1) differs for Re u < 0; 2026-12-08, Rubi 7.2 refused at every sign
        # pattern)
        F = acosh_branch_radicals(fe, F, xs, expr_build, identity)
        # (real mode's real parts, Cl₂ for ∫ asin(a x)/x, Ti₂ for ∫ atan(x) log(x)/x, Re ₂F₁ for ∫ exp(-2 atan(a x)), as
        # their holomorphic continuations, holomorphic_real_parts below; 2026-12-11, 18 of the 2990 sample's complex
        # refusals real mode verifies)
        F isa IntegralWithRootSums || (F = holomorphic_real_parts(F))
        # (an elementary answer only: Ei, Si, Ci, polylogarithms and the real forms of real mode have no complex
        # methods, and the complex routes return those as objects that evaluate them; Gaussians go there too)
        # (real mode's RootSums with `fallback` and Expr input only: as ComplexRealRootSums, principal logarithms, the
        # elementary part beside them a ComplexSpecialTerm when it has Ei, Si, …; 2026-12-08, 16 of the 2990 sample's
        # refusals)
        if F isa IntegralWithRootSums
            (f isa Expr && real_first_output(F.elementary, REAL_FIRST_SPECIAL)) || return nothing
            saw_special === nothing || (saw_special[] = true)
            fallback || return nothing
            xk = string(xs)
            rsl = Any[ComplexRealRootSum(r, xk) for r in F.rootsums]
            el = F.elementary
            real_first_output(el) || (push!(rsl, ComplexSpecialTerm(el, xk)); el = 0)
            G = ComplexIntegralWithRootSums(el, rsl, xk, nothing)
            return complex_answer_ok_signs(fe, G, xk) ? G : nothing
        end
        # (erf and erfi, Ei, Si, Ci, li2 and polylog with `fallback` only, after the complex routes refused, which write
        # erfi throughout and return the others as terms of their own; the first pass notes in saw_special that an answer
        # had them, so that the fallback runs real mode again only then)
        if !real_first_output(F)
            real_first_output(F, REAL_FIRST_SPECIAL) || return nothing
            saw_special === nothing || (saw_special[] = true)
            fallback || return nothing
        end
        # (a holomorphic antiderivative for every real value of the parameters: at each sign pattern)
        # (a complex zero in each branch-cut argument with a parameter, as the complex routes write it: √(a + 0im)
        # evaluates at a < 0 where √a throws; unless the answer then fails the check, where the integrand has the same
        # power of a negated parameter: Julia's -(b + 0im) is -b - 0.0im, below the cut, and the answer's (-b + 0im)
        # takes the other side, 2026-12-08: ∫ (8C + (-b)^(2/3) C x²)/(b x³ - 8) was refused)
        xk = string(xs)
        ok(G) = complex_answer_ok_signs(fe, G, xk)
        Z = complex_zero_args(F, xk)
        ok(F) && return ok(Z) ? Z : F
        # (the complex zero alone where F fails, at a < 0 say: real mode's u/√(u²) sign factors of a parameter
        # expression; 2026-12-11, ∫ x/(a + b e^(-x) + c eˣ) failed at a < 0 < b only without it)
        ok(Z) && return Z
        # (or with the integrand's own logarithms and radicals, where real mode rewrote them as they hold on part of
        # the real line only, integrand_form_candidates below; 2026-12-11, group 2 of the real-vs-complex gap)
        for G in integrand_form_candidates(fe, F, xk)
            ok(G) && return G
        end
        # (real mode's √(A/B²) is √A/|B| on the real line, from √(1 - 1/x²) for asec and acsc: √A/B is
        # holomorphic, and the answer of ∫ x⁶ asec(x)/(x² - 1)^(5/2) for every complex x; 2026-12-11)
        # (or F times the locally constant κ = √A/(B √(A/B²)) = ±1, where the inverse function's own radical is
        # √(1 - 1/x²) and the integrand's √(x² - 1): ∫ (x² - 1)^(5/2) acsc(x)/x³, F′ = -f for Re x < 0, as
        # Rubi writes x √(1 - 1/x²)/√(x² - 1))
        G = split_square_denominators(F)
        G === F && return nothing
        ok(G) && return G
        κs = square_denominator_factors(F)
        length(κs) == 1 || return nothing
        G = :($(κs[1]) * $F)
        ok(G) ? G : nothing
    catch err
        # (any failure of real mode is no answer here, a DivideError for log(x - x) too: the complex routes go on)
        (err isa InterruptException || err isa TimedOut) && rethrow()
        # (real mode's NotElementary of an integrand without parameters noted in saw_nonelem: complex mode raises it
        # where its own routes refuse, risch_integrate.jl; with parameters real mode's decision can rest on their
        # signs; user, 2026-12-11: ∫ x/(√(1 + x) √(1 - x + x²)), elliptic)
        (err isa NotElementary && saw_nonelem !== nothing && isempty(complex_check_params(fe, string(xs)))) &&
            (saw_nonelem[] = err)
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
# real mode's real parts of analytic functions as holomorphic functions of x, on Expr answers. For real x each argument
# is real, and the conjugate of g(z) is ḡ(z̄) with ḡ the function of the conjugate coefficients, so
#   Re g = (g(z) + ḡ(z̄))/2,   Im g = (g(z) - ḡ(z̄))/(2i),   z = ρ e^(iφ), z̄ = ρ e^(-iφ),
# continue off the real line as functions of ρ and φ: the continuation of a real antiderivative is a local
# antiderivative in ℂ (the answer check decides, at every sign pattern):
#   clausen2(φ) = Im Li₂(e^(iφ)),  clausen(n, φ) = Re (n odd) or Im (n even) Liₙ(e^(iφ)),
#   repolylog(n, ρ, φ), impolylog(n, ρ, φ) = Re, Im Liₙ(ρ e^(iφ)),
#   rehyp2f1(k, σ, ρ, φ), imhyp2f1(k, σ, ρ, φ) = Re, Im ₂F₁(k, iσ; 1 + iσ; ρ e^(iφ)), ḡ with -σ
# (Li₁(z) = -log(1 - z), elementary)
const REAL_PART_OPS = (:clausen2, :clausen, :repolylog, :impolylog, :rehyp2f1, :imhyp2f1)
function holomorphic_real_parts(t)
    t isa Expr && t.head === :call || return t
    as = Any[holomorphic_real_parts(a) for a in t.args[2:end]]
    op = t.args[1] isa Symbol ? t.args[1] : nameof(t.args[1])
    op in REAL_PART_OPS || return Expr(:call, t.args[1], as...)
    li(n, z) = n == 1 ? :(-(log(1 - $z))) : :(polylog($n, $z))
    e(s, φ) = :(exp($(s * im) * $φ))
    # (re: ½ (g + ḡ); im: -½ i (g - ḡ))
    part(re, g, gbar) = re ? :(1//2 * ($g + $gbar)) : :($(-im / 2) * ($g - $gbar))
    if op === :clausen2 && length(as) == 1
        φ = as[1]
        return part(false, li(2, e(1, φ)), li(2, e(-1, φ)))
    elseif op === :clausen && length(as) == 2 && as[1] isa Integer
        n, φ = as
        return part(isodd(n), li(n, e(1, φ)), li(n, e(-1, φ)))
    elseif op in (:repolylog, :impolylog) && length(as) == 3 && as[1] isa Integer
        n, ρ, φ = as
        return part(op === :repolylog, li(n, :($ρ * $(e(1, φ)))), li(n, :($ρ * $(e(-1, φ)))))
    elseif op in (:rehyp2f1, :imhyp2f1) && length(as) == 4
        k, σ, ρ, φ = as
        g = :(_₂F₁($k, $im * $σ, 1 + $im * $σ, $ρ * $(e(1, φ))))
        gbar = :(_₂F₁($k, $(-im) * $σ, 1 + $(-im) * $σ, $ρ * $(e(-1, φ))))
        return part(op === :rehyp2f1, g, gbar)
    end
    Expr(:call, t.args[1], as...)
end

# candidate answers from real mode's Expr answer F of f with the integrand's own logarithms and radicals, for the
# complex check to decide:
#  * log(K xᵐ) in f, which real mode writes log K + m log x (for x > 0): log x as (log(K xᵐ) - log K)/m. Where log x
#    multiplies a non-constant function its jump at x < 0 is not constant; ∫ (a + b log(c xⁿ))/(x² √(d - e x) √(d + e x))
#  * (p B)ʳ in f with a parameter p in each term of p B, which real mode writes pʳ Bʳ (for p > 0): F times the locally
#    constant κ = (p B)ʳ/(pʳ (p B/p)ʳ); ∫ (c - a² c x²)^(3/2)/√(asin(a x)), F′ = f for c > 0 only before
# (the log-rewritten answer first, then each κ times F and times the log-rewritten answer)
function integrand_form_candidates(f, F, xk::String)
    xs = Symbol(xk)
    hasx(u) = u === xs || (u isa Expr && any(hasx, u.args))
    isparam(u) = u isa Symbol && u !== xs && !(string(u) in ("π", "pi", "ℯ", "im"))
    iscall(t, op) = t isa Expr && t.head === :call && t.args[1] === op
    out = Any[]
    # (the logarithms log(K xᵐ) of f: K free of x, m free of x, xᵐ the one factor with x)
    logs = Tuple{Any,Any,Any}[]          # (u, K, m)
    function walklog(t)
        t isa Expr || return
        if iscall(t, :log) && length(t.args) == 2
            u = t.args[2]
            fs = iscall(u, :*) ? u.args[2:end] : Any[u]
            ix = findall(hasx, fs)
            if length(ix) == 1
                g = fs[ix[1]]
                m = g === xs ? 1 : (iscall(g, :^) && g.args[2] === xs && !hasx(g.args[3])) ? g.args[3] : nothing
                if m !== nothing && !(g === xs && length(fs) == 1)
                    K = length(fs) == 1 ? 1 : Expr(:call, :*, fs[setdiff(eachindex(fs), ix)]...)
                    push!(logs, (u, K, m))
                end
            end
        end
        foreach(walklog, t.args)
    end
    walklog(f)
    G = F
    if length(logs) == 1 && !any_log_x(f, xs)
        u, K, m = logs[1]
        sub(t) = t isa Expr ? (iscall(t, :log) && length(t.args) == 2 && t.args[2] === xs ?
                 :((log($u) - log($K)) / $m) : Expr(t.head, map(sub, t.args)...)) : t
        # (tidied first: a nested call's answer writes log x as log(((x/(d/e)) d)/e), the outermost call's tidy
        # pass as log x)
        Ft = tidy_expr_answer(F)
        Gt = sub(Ft)
        Gt == Ft || (G = Gt; push!(out, G))
    end
    # (the radicals (p B)ʳ of f with x: sqrt, or a power with an exponent not an integer)
    terms(t) = iscall(t, :+) ? reduce(vcat, map(terms, t.args[2:end])) :
               iscall(t, :-) && length(t.args) == 3 ? vcat(terms(t.args[2]), terms(t.args[3])) :
               iscall(t, :-) && length(t.args) == 2 ? terms(t.args[2]) : Any[t]
    hasfactor(t, p) = t === p || (iscall(t, :*) && any(a -> hasfactor(a, p), t.args[2:end])) ||
                      (iscall(t, :^) && t.args[2] === p && t.args[3] isa Integer && t.args[3] > 0) ||
                      (iscall(t, :-) && length(t.args) == 2 && hasfactor(t.args[2], p))
    κs = Any[]
    function walkrad(t)
        t isa Expr || return
        A, r = iscall(t, :sqrt) && length(t.args) == 2 ? (t.args[2], 1 // 2) :
               iscall(t, :^) && length(t.args) == 3 && !(t.args[3] isa Integer) && !hasx(t.args[3]) ?
                   (t.args[2], t.args[3]) : (nothing, nothing)
        if A !== nothing && hasx(A)
            ts = terms(A)
            for p in unique(filter(isparam, collect_leaves(A)))
                if all(s -> hasfactor(s, p), ts)
                    κ = :($A ^ $r / ($p ^ $r * ($A / $p) ^ $r))
                    any(==(κ), κs) || push!(κs, κ)
                end
            end
        end
        foreach(walkrad, t.args)
    end
    walkrad(f)
    for κ in κs
        push!(out, :($κ * $F))
        G === F || push!(out, :($κ * $G))
    end
    out
end
any_log_x(t, xs) = t isa Expr && ((t.head === :call && t.args[1] === :log && length(t.args) == 2 && t.args[2] === xs) ||
                                  any(a -> any_log_x(a, xs), t.args))
collect_leaves(t, acc = Any[]) = (t isa Expr ? foreach(a -> collect_leaves(a, acc), t.head === :call ? t.args[2:end] : t.args) :
                                  push!(acc, t); acc)

# √(A/B^(2k)) as √A/Bᵏ in an Expr answer (the same object when there is none)
function split_square_denominators(t)
    t isa Expr && t.head === :call || return t
    as = Any[split_square_denominators(a) for a in t.args[2:end]]
    if t.args[1] === :sqrt && length(as) == 1 && as[1] isa Expr && as[1].head === :call && as[1].args[1] === :/ &&
       length(as[1].args) == 3
        A, D = as[1].args[2], as[1].args[3]
        if D isa Expr && D.head === :call && D.args[1] === :^ && length(D.args) == 3 && D.args[3] isa Integer &&
           iseven(D.args[3]) && D.args[3] > 0
            k = D.args[3] ÷ 2
            return :(sqrt($A) / $(k == 1 ? D.args[2] : :($(D.args[2]) ^ $k)))
        end
    end
    all(i -> as[i] === t.args[i + 1], eachindex(as)) ? t : Expr(:call, t.args[1], as...)
end

# the factors √A/(B √(A/B²)) of the distinct √(A/B²) of an Expr answer
function square_denominator_factors(t, acc = Any[])
    t isa Expr && t.head === :call || return acc
    if t.args[1] === :sqrt
        G = split_square_denominators(t)
        G !== t && !any(a -> a.args[3] == t, acc) && push!(acc, :($G / $t))
    end
    foreach(a -> square_denominator_factors(a, acc), t.args[2:end])
    acc
end

# real mode inside complex mode runs for REAL_FIRST_TIME[] seconds at most (within the call's own `timeout`): past it,
# nothing, and the complex routes go on (2026-12-07: a radical integrand of the tests with parameters spent hours of
# real mode in a resultant over a field of parameters; 30 s since 2026-12-08: at 20 s a dozen of the 2990 sample's
# answers, 10-20 s alone, were refused under load)
const REAL_FIRST_TIME = Ref(30.0)
function real_first_timed(g)
    s = call_state()
    old, oldlimit = s.deadline, s.limit
    cap = time_ns() + round(UInt64, 1e9 * REAL_FIRST_TIME[])
    inner = cap < old
    if inner
        s.deadline, s.limit = cap, REAL_FIRST_TIME[]
    end
    try
        g()
    catch err
        # (the call's own deadline passed too: its TimedOut, for the caller)
        (err isa TimedOut && inner && time_ns() < old) || rethrow()
        nothing
    finally
        s.deadline, s.limit = old, oldlimit
    end
end
# (elementary only: the complex routes write Gaussians with erfi throughout, and their answer object evaluates the
# pair of sin(x²) without the cancellation of two erf terms near 0)
# (and ₂F₁, which Julia evaluates at complex arguments; not Ei, Si, Ci, the polylogarithms' real parts; erf and
# erfi, REAL_FIRST_ERF, only after the complex routes refused: real mode chooses between them by the sign of a
# parameter, complex mode writes erfi throughout, and the check at each sign pattern decides; 2026-12-08)
const REAL_FIRST_OUT = (:+, :-, :*, :/, :^, :exp, :log, :sqrt, :sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh,
                        :tanh, :coth, :sech, :csch, :atan, :asin, :acos, :asinh, :acosh, :atanh, :_₂F₁,
                        # (the reciprocal inverse functions too, which Julia evaluates at complex arguments as the
                        # inverse functions of 1/z: asec(z) = acos(1/z), acoth(z) = atanh(1/z); 2026-12-08, 26 of the
                        # 2990 sample's real answers refused for them alone)
                        :acot, :asec, :acsc, :acoth, :asech, :acsch)
# the trigonometric and hyperbolic functions of x as exponentials, exact for every complex argument:
#   sin u = (E - 1/E)/(2i), cos u = (E + 1/E)/2, tan u = (E - 1/E)/(i (E + 1/E)), …, E = exp(i u); sinh u = (e^u - e^-u)/2, …
# (complex mode's last fallback, a rational function of exponentials for the tower routes; 2026-12-08: (a + i a tan)ⁿ
# cosᵐ, Rubi 4.3, 4.4); nothing when f has none
const TRIG_EXP_OPS = (:sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth, :sech, :csch)
function rewrite_trig_exp(f, x, build, lift)
    @nospecialize f x
    xk = string(x)
    bd = Builder(build === nothing ? auto_build(f, x) : build, lift === nothing ? auto_lift(f, x) : lift, x)
    I = mk(bd, :sqrt, bd.lift(-1))
    changed = false
    function rw(t)
        safe_iscall(t) || return t
        args = arguments(t)
        isempty(args) && return t
        nargs = Any[rw(a) for a in args]
        n = opname(operation(t))
        if n in TRIG_EXP_OPS && length(nargs) == 1 && has_x(nargs[1], xk)
            changed = true
            u = nargs[1]
            hyp = n in (:sinh, :cosh, :tanh, :coth, :sech, :csch)
            E = mk(bd, :exp, hyp ? u : mk(bd, :*, I, u))
            Einv = mk(bd, :exp, mk(bd, :*, bd.lift(-1), hyp ? u : mk(bd, :*, I, u)))
            dif = mk(bd, :+, E, mk(bd, :*, bd.lift(-1), Einv))
            sm = mk(bd, :+, E, Einv)
            k = hyp ? bd.lift(1) : I                    # sin = dif/(2i), sinh = dif/2
            base = n in (:sin, :sinh) ? mk(bd, :/, dif, mk(bd, :*, bd.lift(2), k)) :
                   n in (:cos, :cosh) ? mk(bd, :/, sm, bd.lift(2)) :
                   n in (:tan, :tanh) ? mk(bd, :/, dif, mk(bd, :*, k, sm)) :
                   n in (:cot, :coth) ? mk(bd, :/, mk(bd, :*, k, sm), dif) :
                   n in (:sec, :sech) ? mk(bd, :/, bd.lift(2), sm) :
                                        mk(bd, :/, mk(bd, :*, bd.lift(2), k), dif)
            return base
        end
        all(i -> nargs[i] === args[i], eachindex(args)) ? t : term_rebuild(bd, t, nargs)
    end
    g = rw(f)
    changed ? g : nothing
end

const REAL_FIRST_ERF = (:erf, :erfi)
# (the functions of real mode's answers the fallback takes: erf and erfi, which Julia evaluates at complex arguments, and
# those the answer check evaluates by complex versions, complex_check_fn, the answer then a ComplexSpecialTerm;
# 2026-12-08: 114 of the 2990 sample's 159 refusals for them; not real mode's real parts, repolylog, impolylog, clausen)
const REAL_FIRST_NONELEM = (:expinti, :sinint, :cosint, :sinhint, :coshint, :Ei, :Si, :Ci, :Shi, :Chi, :li2, :polylog,
                            :lambertw, :LambertW, :FresnelS, :FresnelC, :fresnels, :fresnelc)
const REAL_FIRST_SPECIAL = (REAL_FIRST_ERF..., REAL_FIRST_NONELEM...)
real_first_output(t, extra = ()) = !(safe_iscall(t) && !isempty(arguments(t))) ||
    ((opname(operation(t)) in REAL_FIRST_OUT || opname(operation(t)) in extra) &&
     all(a -> real_first_output(a, extra), arguments(t)))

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
