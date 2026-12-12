using Test
import SymEngine
import SpecialFunctions
using RischIntegrate
import RischIntegrate as Risch
Risch.HYP_ANSWERS[] = false     # the decision tests expect NotElementary (₂F₁ answers: their own testset)

fd(f, a; h = 1e-6) = (f(a + h) - f(a - h)) / (2h)

# whether the symbolic package defines the SpecialFunctions used in answers (Step 8a)
ti_special_ok(x) = try
    SpecialFunctions.expinti(x); SpecialFunctions.erf(x); SpecialFunctions.erfi(x)
    true
catch
    false
end

# Compare d/dx F with f on the real parts: where F contains log(w) with w < 0 it is
# complex-valued, but Re F' = (Re F)' is still the right derivative. Complex values
# are reported so the offending integrand can be identified.
function antiderivative_ok(F, f, a, evalat)
    d = fd(t -> evalat(F, t), a)
    v = evalat(f, a)
    if d isa Complex && abs(imag(d)) > 1e-8
        @warn "antiderivative is complex-valued at x = $a" integrand = f antiderivative = F value = d
    end
    isapprox(real(d), real(v); rtol = 1e-5, atol = 1e-8)
end

function run_tests(x, evalat, name)
    @testset "$name: elementary integrals in log towers" begin
        fs = (log(x),                       # x log x - x
              log(x)^2,                     # x log^2 x - 2x log x + 2x
              x * log(x),
              (x^2 + 1) * log(x),
              log(x) / x,                   # log^2(x) / 2
              log(x)^2 / x,
              1 / (x * log(x)),             # log(log(x))
              (log(x) + 1) / (x * log(x)),  # log x + log(log x)
              log(x) / (x + 1)^2,           # Hermite in the base, then a log term
              log(x)^3,
              log(x + 1),
              log(x^2 - 1) + log(x - 1))    # two generators
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (1.7, 2.6, 4.1)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: rational functions of exp (no Risch DE needed)" begin
        fs = (exp(x) / (exp(x) + 1),        # log(exp(x) + 1)
              1 / (exp(x) + 1),             # x - log(exp(x) + 1)
              exp(x) / (exp(x) + 1)^2,
              1 / (exp(x) + 1)^2,
              exp(2x) / (exp(x) + 1)^2,
              (exp(x) + 2) / (exp(x) + 1),
              1 / (exp(x) - 1))
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (0.7, 1.6, 2.4)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: exp terms via the Risch differential equation" begin
        fs = (exp(x),                        # exp(x)
              x * exp(x),                    # (x - 1) exp(x)
              x^2 * exp(x),
              (x + 1) * exp(x),
              exp(-x),                       # θ^-1 (Laurent term)
              exp(x) * (x - 1) / x^2,        # exp(x)/x
              exp(1/x) / x^2,                # -exp(1/x)
              2x * exp(x^2),                 # exp(x^2)
              x * exp(x^2),
              exp(2x) + exp(x),
              sinh(x),                       # cosh(x)
              x * exp(x) + exp(x) / (exp(x) + 1),     # RDE part + log part together
              (x^2 + 1) * exp(-x))
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (0.7, 1.6, 2.4)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: irrational and complex quadratic residues (Stage 5a)" begin
        fs = (1 / (x^2 + x + 1),            # (2/sqrt(3)) atan((2x+1)/sqrt(3))
              x / (x^2 + x + 1),
              (x + 3) / (x^2 + 4x + 7),
              1 / (x^2 + 2),                # atan(x/sqrt(2))/sqrt(2)
              1 / (x^2 - 2),                # log((x - sqrt(2))/(x + sqrt(2)))/(2 sqrt(2))
              1 / (x^2 - x - 1),            # d = 5
              (3x + 1) / (x^2 - 3),
              1 / (x^3 - 1),                # rational residue 1/3 together with a quadratic pair
              1 / (x^2 + x + 1)^2,          # Hermite reduction, then a quadratic pair
              1 / (x^2 + 3))
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (2.3, 3.1, 4.7)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: Risch DE over towers" begin
        fs = (exp(x) * (log(x) + 1/x),                 # exp(x) log(x)
              exp(x) * (log(x)^2 + 2log(x)/x),         # exp(x) log(x)^2
              exp(exp(x)) * exp(x),                    # exp(exp(x))
              exp(exp(x)) * (1 + x * exp(x)),          # x exp(exp(x))
              exp(x) * log(x) + exp(x) / x,            # same as the first, reordered
              exp(x + exp(x)),                         # exp(exp(x)): cancellation exponent i0 = -1
              exp(x + exp(x)) * (1 + exp(x)),          # exp(x + exp(x))
              exp(2x + exp(x)),                        # (exp(x) - 1) exp(exp(x)): i0 = -2
              # cancellation with a non-constant homogeneous solution (step 8b): both were
              # wrongly reported NotElementary before; the answer is exp(exp(x)) = θ/(x t^k)
              exp(x + log(x) + exp(x)) / x,            # s0 = -1, c = 1/x
              exp(2x + log(x) + exp(x)) * exp(-x) / x) # s0 = -2 (SymEngine merges it into the above)
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (1.3, 1.9, 2.6)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: non-elementary integrals with SpecialFunctions (Step 8a)" begin
        if ti_special_ok(x)
            fs = (1 / log(x),                      # li(x) = Ei(log x)
                  x / log(x),                      # Ei(2 log x)
                  exp(x^2),                        # √π/2 erfi(x)
                  exp(-x^2),                       # √π/2 erf(x)
                  x^2 * exp(-x^2),                 # -x e^(-x²)/2 + √π/4 erf(x)
                  exp(-x^2 + x),                   # e^(1/4) √π/2 erf(x - 1/2)
                  exp(x) / x,                      # Ei(x)
                  exp(x) / x^2,                    # Ei(x) - e^x/x
                  exp(x) / (x + 1),                # e^(-1) Ei(x + 1)
                  exp(2x) / x,                     # Ei(2x)
                  (x - 1) * exp(x) / x^2 + exp(x) / x,   # e^x/x + Ei(x)
                  exp(1/x),                        # x e^(1/x) - Ei(1/x)
                  exp(exp(x)),                     # Ei(e^x): above the base level
                  exp(x + 1) / x + exp(x))         # e·Ei(x) + e^x: constant field ℚ(e)
            for f in fs
                F = Risch.risch_integrate(f, x)
                for a in (1.3, 1.9, 2.6)
                    @test antiderivative_ok(F, f, a, evalat)
                end
            end
            # ∫ e^x log x = e^x log x - Ei(x): found when log is the top generator (the tower
            # order follows the package's term order); otherwise NotElementary is still correct
            r = try Risch.risch_integrate(exp(x) * log(x), x) catch e; e end
            if r isa Exception
                @test r isa Risch.NotElementary
            else
                @test all(a -> antiderivative_ok(r, exp(x) * log(x), a, evalat), (1.3, 1.9, 2.6))
            end
        else
            @test_skip "SpecialFunctions (expinti, erf, erfi) are not defined for $(typeof(x))"
        end
    end

    @testset "$name: Risch DE with normal denominators in towers (step 9a)" begin
        fs = (exp(exp(x)) * exp(2x) / (exp(x) + 1)^2,                 # exp(e^x)/(e^x + 1)
              exp(exp(x)) * exp(x) * (1 / (exp(x) + 2) - 1 / (exp(x) + 2)^2),   # exp(e^x)/(e^x + 2)
              (1 / (log(x) + 1) - 1 / (x * (log(x) + 1)^2)) * exp(x),           # e^x/(log x + 1)
              exp(sin(x)) * (cos(x) / (2 + cos(x)) + sin(x) / (2 + cos(x))^2)) # exp(sin x)/(2 + cos x), over ℚ(i)
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (1.3, 1.9, 2.6)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: Risch DE cancellation cases (step 9b)" begin
        # direct calls of the tower RDE y' + f y = g with t = log x and f = ±1/x = z'/z (z ∈ ℚ(x)):
        # the homogeneous solution 1/z lies in k, so the triangular/degree arguments need z
        T, t = Risch.build_tower(log(x), string(x))
        X = Risch.liftto(T, Risch.frac(Risch.xpoly(Rational{BigInt})), 1)
        one1 = one(t)
        rhs(f, y) = Risch.D(T, 1, y) + f * y
        for (f, y) in ((one1 / X, t * t),                  # Laurent path, (x y)' = x g
                       (-(one1 / X), X * t),               # ∫ z g = log x = t is allowed
                       (one1 / X, one1 / (t + one1)),      # normal denominator, deg b = deg a
                       (-(one1 / X), X * t / (t + one1)))
            g = rhs(f, y)
            r = Risch.rde(T, 1, f, g)
            @test r !== nothing && rhs(f, r) == g
        end
        # no solution: ∫ x · 1/(x²(x+1)) needs log(x + 1), which is not polynomial in t
        @test Risch.rde(T, 1, one1 / X, one1 / (X * X * (X + one1))) === nothing
    end

    @testset "$name: weak normalisation and residue splitting (step 9c)" begin
        T, t = Risch.build_tower(log(x), string(x))
        Qr = Rational{BigInt}
        X0 = Risch.frac(Risch.xpoly(Qr))                  # x at the base
        k0(c) = Risch.kconst(Qr(c))
        X = Risch.liftto(T, X0, 1)
        one1 = one(t)
        # base level, f with simple poles (rde_base used to refuse these)
        for (f, y) in ((k0(2) / X0, X0),                   # residue 2: q = x², then plain integration
                       (one(X0) / (X0 + k0(1)), X0 * X0),  # residue 1 at x = -1
                       (one(X0) / (k0(2) * X0), X0))       # residue 1/2: weakly normalised already
            g = Risch.D(T, 0, y) + f * y
            r = Risch.rde(T, 0, f, g)
            @test r !== nothing && Risch.D(T, 0, r) + f * r == g
        end
        # log level, f with a simple pole at t = log x
        for (f, y) in ((one1 + (2 * one1 / X) / t, t * t),  # residue 2 at t: q = t², then f̃ = 1
                       ((one1 / X) / t, one1))              # residue 1: f̃ = 0, z = log x = t
            g = Risch.D(T, 1, y) + f * y
            r = Risch.rde(T, 1, f, g)
            @test r !== nothing && Risch.D(T, 1, r) + f * r == g
        end
        # residue (Rothstein–Trager) splitting: exponents 1 and 3 on irreducible quadratics
        p1, p2 = X0 * X0 + k0(1), X0 * X0 + X0 + k0(1)
        dp1, dp2 = Risch.D(T, 0, p1), Risch.D(T, 0, p2)
        @test Risch.logderiv_status(T, 0, dp1 / p1 + k0(3) * dp2 / p2) === :yes
        @test Risch.logderiv_status(T, 0, dp1 / p1 + k0(1 // 2) * dp2 / p2) === :no
    end

    @testset "$name: radicals by substitution (step 10a)" begin
        fs = (sqrt(x), x * sqrt(x), 1 / sqrt(x),
              x^2 * x^(1//3),                      # t = x^(1/3)
              x / sqrt(x + 1),                     # 2(t³/3 - t), t = √(x+1)
              sqrt(x + 1) / x,                     # 2t + log((t-1)/(t+1)): t > 1 here
              1 / (x * sqrt(x - 1)),               # 2 atan(√(x-1))
              sqrt(x) + x^(1//3),                  # n = 6
              1 / (sqrt(x) + 1),                   # 2√x - 2 log(√x + 1)
              sqrt((x + 2) / (x + 1)),             # linear-fractional radicand
              exp(sqrt(x)),                        # 2(√x - 1) e^√x: an exp level over ℚ(t)
              log(sqrt(x)),                        # a log level over ℚ(t)
              sin(sqrt(x)))                        # trig over ℚ(i)(t): 2 sin √x - 2√x cos √x
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (1.3, 1.9, 2.6)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        F = Risch.risch_integrate(sqrt(x) + sqrt(x + 1) + sqrt(x + 2), x)    # x = t², then two roots (step BQ)
        @test antiderivative_ok(F, sqrt(x) + sqrt(x + 1) + sqrt(x + 2), 2.0, evalat)
        @test_throws Risch.NotElementary Risch.risch_integrate(sqrt(x^3 + 1) + sqrt(x^3 + 2) + sqrt(x^3 + 3), x)  # phase 3a
        @test_throws Risch.NotElementary Risch.risch_integrate(1 / sqrt(x^3 + 1), x)  # elliptic (SI2 phase 1)
        # √(log x): x = eᵘ (step LU, round 11), an erfi answer (its special terms kept as Expr for SymEngine)
        @test occursin("erfi", string(Risch.risch_integrate(sqrt(log(x)), x)))
        F = Risch.risch_integrate(sqrt(x + sqrt(x + 1)), x)   # nested: u = √(x + 1) (step NR)
        @test antiderivative_ok(F, sqrt(x + sqrt(x + 1)), 2.0, evalat)
    end

    @testset "$name: radicands that are odd powers (step RP)" begin
        # u = c·w^m, m odd, c = r^m: u^e = (r w)^(e m), then 10a / 10b / 10d with the base r w
        fs = (1 / sqrt(x^3), sqrt(x^3), x * sqrt((x + 1)^3), 1 / sqrt((x^2 + 1)^3), sqrt((x^2 + 1)^3),
              x^2 * (8x^3)^(1 // 3), 1 / sqrt(((x + 2) / (x + 1))^3), sqrt(x^3) + sqrt(x + 1),
              sin(x) / sqrt(cos(x)^3))                      # after the substitution u = cos x (US)
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (0.5, 0.9, 1.3)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        @test_throws Risch.NotElementary Risch.risch_integrate(sqrt(x^6 + 1), x)      # genus 2 (SI2 phase 1)
    end

    @testset "$name: non-elementary remainders as ₂F₁ terms (phase 6, H1)" begin
        # ∫ xᵐ(α + βxⁿ)^q = α^q x^(m+1)/(m+1) ₂F₁(-q, (m+1)/n; (m+1)/n + 1; -βxⁿ/α) for the residue-free
        # remainder of a binomial radicand (α > 0); the elementary parts stay as they are
        Risch.HYP_ANSWERS[] = true
        try
            val(F, a) = F isa Risch.IntegralWithRootSums ? F(a) : real(evalat(F, complex(a)))
            for (f, pts) in ((1 / sqrt(x^3 + 1), (0.5, 2.0)), (sqrt(x^3 + 1), (0.5, 2.0)),
                             (1 / (x^2 * sqrt(x^3 + 1)), (0.5, 2.0)), (1 / sqrt(1 - x^3), (0.3, -2.0)),
                             (sqrt(x^6 + 1), (0.5, 1.5)), (x / (x^4 + 1)^(1 // 3), (0.5, 2.0)),
                             ((x^2 + 1)^(1 // 3), (0.5, 2.0)),
                             (1 / (x^3 + 1)^(1 // 3) + x^2 / sqrt(x^4 + 1), (0.5, 2.0)))   # log part + ₂F₁
                F = Risch.risch_integrate(f, x)
                @test F isa Risch.IntegralWithRootSums
                for a in pts
                    @test isapprox(fd(t -> val(F, t), a), real(evalat(f, a)); rtol = 1e-6)
                end
            end
            @test occursin("₂F₁(1/2, 1/3; 4/3; -x^3)", string(Risch.risch_integrate(1 / sqrt(x^3 + 1), x)))
            # incomplete gamma (H3): ∫ xˢ e^(bx+d) = -e^d (-b)^(-s-1) Γ(s+1, -bx), b < 0, s ∉ ℤ (half-integers: erf)
            for (f, pts) in ((x^(1 // 3) * exp(-x), (0.5, 2.0)), (exp(-2x) / x^(1 // 3), (0.5, 2.0)),
                             (x^(5 // 4) * exp(1 - x), (0.5, 2.0)), (3x^(1 // 3) * exp(-x) + x^2 * exp(-x), (0.5, 2.0)))
                F = Risch.risch_integrate(f, x)
                for a in pts
                    @test isapprox(fd(t -> val(F, t), a), real(evalat(f, a)); rtol = 1e-6)
                end
            end
            # α < 0 (the argument would cross the branch cut on the domain), or not a binomial: still decided
            @test_throws Risch.NotElementary Risch.risch_integrate(1 / sqrt(x^3 - 1), x)
            @test_throws Risch.NotElementary Risch.risch_integrate(1 / sqrt(x^3 + x + 1), x)
        finally
            Risch.HYP_ANSWERS[] = false
        end
    end

    @testset "$name: denesting square roots (step DN)" begin
        # √(a + b√c) = √((a+d)/2) + sign(b)·√((a-d)/2) when a² - b²c = d² in ℚ(x); valid on the interval of a
        # sample point
        for (f, pts) in ((sqrt(x + sqrt(x^2 - 1)), (1.5, 3.0)), (1 / sqrt(x + sqrt(x^2 - 1)), (1.5, 3.0)),
                         (x / sqrt(x + sqrt(x^2 - 1))^3, (1.5, 3.0)),
                         (sqrt(x + 2sqrt(x - 1)), (2.5, 4.0)), (sqrt(x - 2sqrt(x - 1)), (2.5, 4.0)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        # not denestable, a² - b²c = -s²: biquadratic over ℚ(i) (u₁ = y₂ + i s/y₂, u₁² = 2a + 2is), Euler
        # substitution over ℚ(i), exact real parts
        for (f, pts) in ((1 / ((1 + x^4) * sqrt(sqrt(1 + x^4) - x^2)), (0.5, 1.5, -0.7)),     # Rubi
                         (sqrt(sqrt(1 + x^4) + x^2) / (1 + x^4), (0.5, 1.5)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test isapprox(fd(t -> real(evalat(F, complex(t))), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
        # residues outside ℚ(i) in the conjugate piece: not yet
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(sqrt(sqrt(1 + x^4) - x^2), x)
    end

    @testset "$name: radicals of radicands with repeated factors (step SQ)" begin
        # u = s² w, w squarefree: Y = √u/s with Y² = w on every interval (whatever the sign of s); the
        # answers are checked on both sides of the zeros of s
        for (f, pts) in ((1 / sqrt(x^3 - 5x^2 + 3x + 9), (-0.5, 1.0, 2.0, 4.0, 6.0)),   # (x - 3)²(x + 1), Rubi
                         (1 / sqrt(x^3 - 5x^2 + 3x + 9)^3, (-0.5, 1.0, 4.0, 6.0)),
                         (sqrt(x^3 - 5x^2 + 3x + 9), (-0.5, 1.0, 4.0, 6.0)),
                         (x / sqrt((x - 1)^2 * (x^2 + 1)), (-2.0, 0.5, 2.0, 3.0)),    # Euler, w quadratic
                         (sqrt(x^5 + x^4), (-0.5, 1.0, 2.0)),                         # x⁴(x + 1)
                         (sqrt(x^2 + 2x + 1), (-3.0, 1.0)),                           # |x + 1|: w constant
                         (sqrt(2 * (x - 1)^2) / (x + 1), (-0.5, 0.0, 2.0)),
                         # rational u = c S² W/(T² V): s = S/(T V), w = c W V
                         (sqrt((2x^2 - x^4) / (1 - x^2)^2), (-0.5, 0.5, 1.2)),
                         (x * sqrt((x + 1) / (x - 1)^2), (0.5, 2.0)),
                         (1 / sqrt(x^2 * (x + 1) / (x + 2)), (-0.5, 0.5, 1.5)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        for f in (1 / sqrt((x + 2)^2 * (x^3 + 1)), 1 / (x * sqrt(x^2 * (x^3 + 1))))   # w = x³ + 1: genus 1
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
        # index n ≥ 3: u = sⁿ (x - a)ʲ (x - b)ᵏ with n | j + k is genus 0, u^(1/n) = s (x - b)^((j+k)/n) v^(j/n),
        # v = (x - a)/(x - b) (step 10a); t is printed through u^(1/n)
        for (f, pts) in ((1 / ((x - 1)^2 * (x + 1))^(1 // 3), (1.5, 3.0, -0.5)),          # Rubi
                         (((x - 1)^2 * (x + 1))^(1 // 3) / x^2, (1.5, 3.0, -0.5)),
                         (1 / (x^3 - 5x^2 + 3x + 9)^(1 // 3), (-0.5, 2.0, 5.0)),
                         (1 / (x^3 - 5x^2 + 3x + 9)^(4 // 3), (-0.5, 2.0, 5.0)),
                         (x * ((x + 2)^3 * (x - 1))^(1 // 4), (1.5, 3.0)),
                         (((x + 1)^2 * (x - 2)^4)^(1 // 3), (2.5, 4.0, 0.5)),
                         ((x^2 - 2x + 1)^(1 // 5) / (1 - x), (0.31, 0.57, 2.0)))   # apostol 21: both sides of 1
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test isapprox(fd(t -> real(evalat(F, complex(t))), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
    end

    @testset "$name: products of radicals of any index: Hermite reduction (SI2 phase 3a)" begin
        for (f, pts) in (((3x^8 - 2x^5 - x^2 * (3x^3 - 1)^(2 // 3)) / (3x^3 - 1)^(3 // 4), (1.0, 2.0)),   # Rubi
                         (1 / (x^3 + 1)^(4 // 3), (0.5, 2.0)),                     # x/(x³+1)^(1/3)
                         (1 / (x^4 + 1)^(5 // 4), (0.5, 2.0)),
                         (x^2 / (x^3 + 1)^(1 // 3), (0.5, 2.0)),
                         (((x + 1)^(1 // 3) + (x + 2)^(1 // 4)) / ((x + 1)^(1 // 3) * (x + 2)^(1 // 4)), (0.5, 2.0)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test isapprox(fd(t -> real(evalat(F, complex(t))), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
        # Chebyshev: ∫ xᵐ(1 + 2xⁿ)ᵖ is elementary iff (m+1)/n or (m+1)/n + p is an integer (p ∉ ℤ): every
        # case is decided (with the log part of phase 3b)
        val(F, a) = F isa Risch.IntegralWithRootSums ? F(a) : real(evalat(F, complex(a)))
        for n in (3, 4), m in (0, 1, 2), p in (1 // 3, -2 // 3, 1 // 4, -3 // 4)
            f = x^m * (1 + 2x^n)^p
            if isinteger((m + 1) // n) || isinteger((m + 1) // n + p)
                F = Risch.risch_integrate(f, x)
                @test isapprox(fd(t -> val(F, t), 1.7), real(evalat(f, 1.7)); rtol = 1e-5)
            else
                @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
            end
        end
    end

    @testset "$name: Kummer radicals with a square base: σ = sign(b) where b < 0 too" begin
        # (bᵐ)^e = |b|^(e m) for even m: real on both sides of b = 0, the answer is σ ∫ … with σ = √(b²)/b
        for f in (sqrt((1 - x^2)^2 / (1 + x^2)^2), sqrt((1 + x)^2 / (1 + x^2)) * sqrt((1 - x)^2 / (1 + x^2)),
                  sqrt((x - 1)^2 * (x + 2)^2) / (x^2 + 1), sqrt((x - 1)^2 / (x + 1)^2) + sqrt(x^2),
                  sqrt(1 + sin(x)) * sqrt(1 - sin(x)))
            F = Risch.risch_integrate(f, x)
            for a in (-3.0, -1.5, -0.5, 0.3, 0.7, 2.0, 4.0)
                @test isapprox(fd(t -> real(evalat(F, complex(t))), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
    end

    @testset "$name: the log part for one radical of index q ≥ 3 (SI2 phase 3b)" begin
        # residues r·μ_q with rᵠ in one class tᵠσ; v vanishing at one place of each orbit; the answer is a
        # RootSum over αᵠ = 1 or over zᵠ = σ
        val(F, a) = F isa Risch.IntegralWithRootSums ? F(a) : real(evalat(F, complex(a)))
        for (f, pts) in ((1 / (x^3 + 1)^(1 // 3), (0.5, 2.0)),                          # residues at ∞
                         ((x^3 - 1) / (x^3 + 2)^(1 // 3), (0.5, 2.0)),                  # Rubi
                         (1 / ((x^3 - 1) * (x^3 + 2)^(1 // 3)), (2.0, 3.0)),            # Rubi: finite residues
                         ((3 + 4x^4)^(1 // 4) / x^2, (0.5, 2.0)),                       # Rubi: ℚ(4^(1/4)) = ℚ(√2)
                         (x^2 * (3 + 4x^4)^(5 // 4), (0.5, 2.0)),                       # Rubi
                         (1 / ((x^4 + 1) * (x^4 + 2)^(1 // 4)), (0.5, 2.0)),            # Rubi: class -1, α⁴ + 1
                         ((x^4 + 1)^(3 // 4) / (x^4 + 2)^2, (0.5, 2.0)),                # Rubi
                         (1 / ((x^3 + 3x^2 + 3x) * (x^3 + 3x^2 + 3x + 3)^(1 // 3)), (0.5, 2.0)),   # Rubi
                         (1 / (x * (2x^7 - 27)^(2 // 3)), (2.0, 3.0)),                   # Rubi: ∞ ramified, v = y + 3
                         ((x^7 + 1)^(2 // 3) / x^8, (0.5, 2.0)),                         # Rubi
                         (1 / (x * (x^5 + 1)^(1 // 3)), (0.5, 2.0)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test isapprox(fd(t -> val(F, t), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
    end

    @testset "$name: real forms (log + atan) of the phase-3b log parts" begin
        # Σ_r r log v(r) over r^q = σ (or α^q = 1): real roots give (r/2) log(v²), conjugate pairs
        # μ cos θ log(Re² + Im²) - 2μ sin θ atan(Im/Re); cos, sin in square roots for q = 3, 4, 6 (and 8, 12)
        for (f, pts) in ((1 / (x^3 + 1)^(1 // 3), (0.5, 2.0, -0.5)),
                         (1 / ((x^3 - 1) * (x^3 + 2)^(1 // 3)), (2.0, 3.0)),
                         ((3 + 4x^4)^(1 // 4) / x^2, (0.5, 2.0)),
                         (1 / ((x^4 + 1) * (x^4 + 2)^(1 // 4)), (0.5, 2.0)),          # roots of z⁴ = -1
                         (1 / (x * (x^6 + 1)^(1 // 6)), (0.5, 2.0)),
                         (1 / (x * (x + 1)^(1 // 3) * (x - 1)^(2 // 3)), (2.0, 3.0)))
            F = Risch.risch_integrate(f, x)
            @test !(F isa Risch.IntegralWithRootSums)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)                       # real-valued at real points
            end
        end
        # q = 5: cos(2π/5) needs nested radicals: the RootSum stays
        @test Risch.risch_integrate(1 / (x * (x^5 + 1)^(1 // 5)), x) isa Risch.IntegralWithRootSums
    end

    @testset "$name: several residue classes, residues of both signs (SI2 phase 3b)" begin
        # classes σᵢ with σᵢ/σⱼ not q-th powers in ℚ(ζ_q) are independent: each class on its own
        val(F, a) = F isa Risch.IntegralWithRootSums ? F(a) : real(evalat(F, complex(a)))
        for (f, pts) in ((1 / ((x^3 - 1) * (x^3 + 2)^(1 // 3)) + (x^3 - 1) / (x^3 + 2)^(1 // 3), (2.0, 3.0)),   # 9 and 1
                         (1 / ((x^3 - 1) * (x^3 + 2)^(1 // 3)) + 1 / (x * (x^3 + 2)^(1 // 3)), (2.0, 3.0)),      # 9 and 4
                         (1 / (x^3 + 1)^(1 // 3) + 1 / (x * (x^3 + 1)^(1 // 3)), (0.5, 2.0)))   # one class, both signs
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test isapprox(fd(t -> val(F, t), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
        # q = 2 with classes -1 and 5: √-1 and √5 are independent over ℚ (the log of x²/((1 + 2x²)√(3 + 5x²)))
        let f = x^2 / ((1 + 2x^2) * sqrt(3 + 5x^2))
            F = Risch.risch_integrate(f, x)
            for a in (-1.3, 0.4, 2.0)
                @test isapprox(fd(t -> val(F, t), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
        # one class of infinite order is enough
        @test_throws Risch.NotElementary Risch.risch_integrate(1 / (x^3 + 1)^(1 // 3) + 1 / ((x - 2) * (x^3 + 1)^(1 // 3)), x)
        # q = 4 with classes -1 and 8: (-4)^(1/4) ∈ ℚ(i), they may be dependent: no decision for the sum, but
        # each term has an elementary integral (term by term, step LS)
        let f = 1 / ((x^4 + 1) * (x^4 + 2)^(1 // 4)) + 1 / (x * (x^4 + 2)^(1 // 4))
            F = Risch.risch_integrate(f, x)
            for a in (0.5, 2.7)
                @test isapprox(fd(t -> val(F, t), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
    end

    @testset "$name: several radicands in one component (SI2 phase 3b)" begin
        # θ = Π bₖ^rₖ: the integral basis ωⱼ = Π bₖ^{j rₖ} replaces y^k (KumCurve)
        val(F, a) = F isa Risch.IntegralWithRootSums ? F(a) : real(evalat(F, complex(a)))
        for (f, pts) in ((1 / (x * (x + 1)^(1 // 3) * (x - 1)^(2 // 3)), (2.0, 3.0)),     # genus 0
                         (1 / ((x + 1)^(1 // 3) * (x - 1)^(2 // 3)), (2.0, 3.0)),
                         (x / ((x + 2)^(1 // 3) * (x - 1)^(2 // 3) * (x + 3)), (2.0, 3.0)),
                         (1 / ((x + 1)^(1 // 4) * (x - 1)^(3 // 4)), (2.0, 3.0)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test isapprox(fd(t -> val(F, t), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
        for f in (1 / ((x^2 + 1)^(1 // 3) * (x - 1)^(2 // 3)), 1 / (x * (x^2 + 1)^(1 // 3) * (x - 1)^(1 // 3)))
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
        # genus 0, search over L off (Nmax = 0): the decision finds order 1 and constructs (q = 3: prime path,
        # q = 4: T_G); the rest reduces exactly
        b0 = Risch.Builder(Risch.auto_build(x, x), Risch.auto_lift(x, x), x)
        Q, QX = Risch.Q, Risch.UPoly{Risch.Q}
        bs = [QX(Q[1, 1]), QX(Q[-1, 1])]
        for (rs, g) in (([Q(1, 3), Q(2, 3)], Risch.frac(QX(Q[1]), QX(Q[0, -1, 0, 1]))),
                        ([Q(1, 4), Q(3, 4)], Risch.frac(QX(Q[1]), QX(Q[-1, 0, 1]))))
            _, _, P, R, D = Risch.kum_component(bs, rs, g, "θ"; needlog = true)
            C = Risch.KumCurve(bs, rs)
            lp = Risch.kum_log_part(C, P, R, D, "θ", b0, "x"; Nmax = 0)
            @test lp isa Tuple
            lp isa Tuple && @test !(Risch.kum_component(bs, rs, Risch.frac(P, C.A) + Risch.frac(R, C.A * D) - lp[1],
                                                         "θ") isa Exception)
        end
    end

    @testset "$name: deciding the log part for an index q ≥ 3 (SI2 phase 3b)" begin
        # q prime: Δ torsion iff its χ-part is iff elementary; the order N₁ of Δ mod one prime, then N₁Δ̄
        # at another prime (different orders: infinite order), or one exact test at N₁ over L
        for f in (1 / ((x - 2) * (x^3 + 1)^(1 // 3)), 1 / ((x - 1) * (x^3 + 2)^(1 // 3)),
                  1 / ((x - 1) * (x^4 + 1)^(1 // 3)), 1 / ((x - 2) * (x^5 + 1)^(1 // 5)))
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
        # q composite: T = Π_{ℓ|q}(1 - τ^(q/ℓ)) removes the parts of order < q; orders of T·Δ mod p ≡ 1 mod q
        @test Risch.kum_T(4) == [1, 0, -1, 0] && Risch.kum_T(6) == [1, 0, -1, -1, 0, 1]
        for f in (1 / ((x - 1) * (x^4 + 2)^(1 // 4)), 1 / ((x - 2) * (x^4 + 1)^(1 // 4)),
                  x / ((x - 1) * (x^4 + 3)^(3 // 4)), 1 / ((x - 2) * (x^6 + 1)^(1 // 6)), 1 / ((x - 1) * (x^3 + 2)^(1 // 6)))
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
        # consistency: with the search over L switched off (Nmax = 0), torsion cases are still found from
        # the order mod p, never declared non-elementary
        b0 = Risch.Builder(Risch.auto_build(x, x), Risch.auto_lift(x, x), x)
        Q, QX = Risch.Q, Risch.UPoly{Risch.Q}
        for (b, p, q, g) in ((QX(Q[1, 0, 0, 1]), 2, 3, Risch.frac(QX(Q[1]), QX(Q[0, 1, 0, 0, 1]))),
                             (QX(Q[1, 0, 0, 1]), 2, 3, Risch.frac(QX(Q[1]), QX(Q[1, 0, 0, 1]))),
                             (QX(Q[1, 0, 0, 0, 0, 1]), 2, 3, Risch.frac(QX(Q[1]), QX(Q[0, 1, 0, 0, 0, 0, 1]))),
                             (QX(Q[-27, 0, 0, 0, 0, 0, 0, 2]), 1, 3, Risch.frac(QX(Q[1]), QX(Q[0, -27, 0, 0, 0, 0, 0, 0, 2]))))
            c = Risch.kum_component([b], [Q(p, q)], g, "θ"; needlog = true)
            @test c isa Tuple
            _, _, P, R, D = c
            @test Risch.kum_log_part(b, p, q, P, R, D, "θ", b0, "x"; Nmax = 0) isa Tuple
        end
        # composite q, Nmax = 0: the log part is constructed from N·T_G·Δ over L (T_G the Galois trace of T,
        # Θ = χ(T_G) = q here) and what is left reduces exactly (phase 3a)
        @test Risch.kum_TG(6) == [2, 1, -1, -2, -1, 1] && Risch.kum_Theta(Risch.kum_TG(6), 6) == 6
        for (b, p, q, g) in ((QX(Q[1, 0, 0, 0, 1]), 3, 4, Risch.frac(QX(Q[1]), QX(Q[0, 1, 0, 0, 0, 1]))),
                             (QX(Q[1, 0, 0, 0, 1]), 3, 4, Risch.frac(QX(Q[1]), QX(Q[1, 0, 0, 0, 1]))),
                             (QX(Q[1, 0, 0, 0, 0, 0, 1]), 5, 6, Risch.frac(QX(Q[1]), QX(Q[0, 1, 0, 0, 0, 0, 0, 1]))),
                             (QX(Q[3, 0, 0, 0, 4]), 1, 4, Risch.frac(QX(Q[1]), QX(Q[0, 0, 1]))))
            _, _, P, R, D = Risch.kum_component([b], [Q(p, q)], g, "θ"; needlog = true)
            lp = Risch.kum_log_part(b, p, q, P, R, D, "θ", b0, "x"; Nmax = 0)
            @test lp isa Tuple
            lp isa Tuple && @test !(Risch.kum_component([b], [Q(p, q)], Risch.frac(P, b) + Risch.frac(R, b * D) - lp[1],
                                                         "θ") isa Exception)
        end
    end

    @testset "$name: two square roots: the biquadratic splitting (step BQ)" begin
        # f = f₀ + f₁√a + f₂√b + f₃√a√b: each Galois projection on its own (Liouville), √a√b as √(ab)
        ya, yb = sqrt(1 + x^3), sqrt(1 - 2x + x^5)
        for (f, pts) in (((-2ya + 5x^4 * ya - 3x^2 * yb) / (2ya * yb), (0.2, 1.3, 2.0)),   # Rubi: √(x⁵-2x+1) - √(x³+1)
                         (1 / (x * sqrt(x^3 + 1)) + x / sqrt(x^4 + 1), (0.5, 2.0)),
                         (1 / (sqrt(x + 1) * sqrt(x^3 + 1)), (0.5, 2.0)),                  # √(ab) = (x+1)√(x²-x+1)
                         ((sqrt(x^3 + 1) + sqrt(x^3 + 2)) / (x * sqrt(x^3 + 1) * sqrt(x^3 + 2)), (0.5, 2.0)),
                         (x^2 / (sqrt(x^3 + 1) * sqrt(x^3 + 2)), (0.5, 2.0)),             # ab of genus 2: Pell
                         (sqrt(x^3 + x) * sqrt(x^3 + 2x) / x^2, (0.5, 2.0)))              # ab = x²(…): step SQ
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test isapprox(fd(t -> real(evalat(F, complex(t))), a), real(evalat(f, a)); rtol = 1e-5)
            end
        end
        for f in (sqrt(x^3 + 1) * sqrt(x^4 + 1),                        # √(ab), genus 3
                  1 / (sqrt(x^3 + 1) + sqrt(x^3 + 2)))                   # = √(x³+2) - √(x³+1)
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
    end

    @testset "$name: Hermite reduction on y² = a, genus ≥ 1 (SI2 phase 1)" begin
        fs = (3x^2 / (2 * sqrt(x^3 + 1)),                       # √(x³+1)
              (x^3 - 2) / sqrt((x^3 + 1)^3),                    # -2x/√(x³+1)
              (x^3 - x) / (2 * x^2 * sqrt(x^3 + x)),            # √(x³+x)/x: a pole at a ramified place
              (5x^4 + 1) / sqrt(x^5 + x + 1)^3 * (x^5 + x + 1) / 2,   # √(x⁵+x+1), genus 2
              x^2 + 1 / (x^2 + 1) + 3x^2 / (2 * sqrt(x^3 + 1)))     # with a rational part
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (0.5, 1.3, 2.6)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        for f in (1 / sqrt(x^3 + 1),                            # first kind
                  x / sqrt(x^3 + 1),                            # second kind
                  sqrt(x^3 + 1), 1 / sqrt(x^3 + 1)^3, 1 / (x^2 * sqrt(x^3 + 1)),
                  x * sqrt(x^3 + 1)^3, 1 / sqrt(x^4 + 1), x^2 / sqrt(x^4 + 1))
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
    end

    @testset "$name: residues at infinity, polynomial Pell equation (SI2 phase 2)" begin
        fs = (x / sqrt(x^4 + 1),                                # log(x² + √(x⁴+1))/2
              x * sqrt(x^4 + 1),                                # with an algebraic part
              (2x + 1) / sqrt(x^4 + 2x^3 + x^2 + 1),            # log(x² + x + √…)
              x^2 / sqrt(x^6 + 1),                              # genus 2
              (6x^5 + 2x) / sqrt((x^6 + x^2)^2 - 4),            # genus 5
              x / sqrt(x^4 + 10x^2 - 96x - 71))                 # Trager: a unit of degree 8
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (6.0, 7.5, 9.0)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        # genus 1: ∞₊ - ∞₋ of infinite order (Mazur's bound)
        for f in (x^2 / sqrt(x^4 + x^3 + 1), x / sqrt(x^4 + x + 1), (x + 1) / sqrt(x^4 + 1))
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
    end

    @testset "$name: rational residues at finite places, torsion divisors (SI2 phase 2)" begin
        y = sqrt(x^4 + x^3 + 3x^2 + 2x + 1)                     # (x² + x + 1)² - x³: v = x² + x + 1 + y, N(v) = x³
        y6 = sqrt(x^6 + 2x^3 - 3x + 1)                          # (x³ + 1)² - 3x, genus 2
        dlv = (2x + 1 + (4x^3 + 3x^2 + 6x + 2) / (2y)) / (x^2 + x + 1 + y)
        fs = (1 / (x * sqrt(x^3 + 1)),                          # log((x³ + 2 - 2√…)/x³)/3, N = 3
              sqrt(x^3 + 1) / x,                                # with an algebraic part
              (3x^3 + 2) / (x * sqrt(x^3 + 1)^3),
              (x^2 + 1) / (x * sqrt(x^4 + 1)),                  # finite and infinite residues
              1 / (x * sqrt(x^4 + 1)),
              1 / (x * sqrt(x^5 + 1)),                          # genus 2, N = 5
              1 / (x * sqrt(x^6 + 1)),
              dlv, dlv - 1 / x,                                 # residues 3/2 at a finite place, -1/2 at ∞₊
              (3x^2 + (6x^5 + 6x^2 - 3) / (2y6)) / (x^3 + 1 + y6))
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (2.0, 3.5, 5.0)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        # genus 1: the divisor has infinite order (Mazur's bound)
        for f in (1 / (x * sqrt(x^4 + x + 1)), x * dlv + 7 / (x * y),
                  1 / ((x + 1) * sqrt(x^3 + 1)))                # (x + 1) | a: no residues after reduction
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
    end

    @testset "$name: quadratic irrational residues ±s√d (SI2 phase 2)" begin
        fs = (1 / (x * sqrt(x^3 + 2)),                          # (√2/6) log(…): residues ±1/√2
              1 / (x * sqrt(x^3 - 2)),                          # imaginary residues: -(√2/6) atan(…)
              1 / (x * sqrt(x^5 - 3)),                          # genus 2, atan
              x / sqrt(2x^4 + 1),                               # ∞ a place of degree 2: (√2/4) log(x² + √(2x⁴+1)/√2)
              1 / (x * sqrt(x^6 + 2)) + x^2 / sqrt(x^6 + 2))    # two classes, √2 and ℚ
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (2.0, 3.5, 5.0)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        # genus 1, infinite order over ℚ(√d) (Kamienny–Kenku–Momose: N ≤ 18)
        for f in (1 / ((x - 1) * sqrt(x^4 + x + 1)),            # ℚ√3
                  1 / ((x - 1) * sqrt(x^3 + 1)),                # ℚ√2
                  1 / ((x + 2) * sqrt(x^3 + 1)),                # ℚ√-7
                  1 / (x * sqrt(x^3 + 2)) + 1 / ((x + 1) * sqrt(x^3 + 2)),   # the ℚ class fails
                  1 / ((x - 2) * sqrt(x^3 + 1)))                # (2, 3) is torsion, ∫1/√(x³+1) is left
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
    end

    @testset "$name: torsion orders mod p; genus 2; residues of degree 4 (SI2 phase 2)" begin
        # genus 2: the orders of the divisor modulo two primes differ
        for f in (x^2 / sqrt(x^6 + x + 1),                      # ∞₊ - ∞₋
                  1 / ((x - 1) * sqrt(x^5 + 1)),                # residues ±1/√2
                  1 / ((x + 1) * sqrt(x^5 + 3)))
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
        # residues of degree 4, ℚ-independent: P₁ - σP₁ over a quartic field has infinite order
        for f in (1 / ((x^2 + 1) * sqrt(x^3 + 1)), 1 / ((x^2 - 2) * sqrt(x^3 + 1)))
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
        # torsion found mod p, then one exact test
        for f in (1 / (x * sqrt(x^5 + 1)), x / sqrt(x^4 + 10x^2 - 96x - 71))
            F = Risch.risch_integrate(f, x)
            for a in (6.0, 7.5)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        # residues of degree > 4: not yet
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(1 / ((x^3 + 2) * sqrt(x^3 + 1)), x)
    end

    @testset "$name: the log part for residues of degree 4: RootSums over a quartic field (SI2 phase 2)" begin
        # P₁ = (1 + √2, (1 + √2)√6) is 4-torsion on y² = 3(x³ - x) (the twist of the 4-torsion point
        # (1 + √2, (1 + √2)√2) of y² = x³ - x), so N(P₁ - σP₁) is principal for N = 2; residues (√2 ∓ 1)/(4√3)
        val(F, a) = F isa Risch.IntegralWithRootSums ? F(a) : real(evalat(F, complex(a)))
        for f in (1 / ((x^2 - 2x - 1) * sqrt(3x^3 - 3x)) + 1 / (4 * sqrt(3x^3 - 3x)),   # L = ℚ(√2, √3)
                  1 / ((x^2 - 2x - 1) * sqrt(x^3 - x)) + 1 / (4 * sqrt(x^3 - x)))      # L = ℚ(√2): r₁ ∈ ℚ(α₁)
            F = Risch.risch_integrate(f, x)          # r₁ = (√6 - √3)/12 is multiquadratic: logs with √3, √6 (classes)
            for a in (1.7, 2.6, 4.1)
                h = 1e-5
                @test isapprox((val(F, a + h) - val(F, a - h)) / (2h), real(evalat(f, a)); rtol = 1e-5)
            end
        end
        # the same log part, but ∫ -dx/(4√(3x³ - 3x)) is left (first kind)
        @test_throws Risch.NotElementary Risch.risch_integrate(1 / ((x^2 - 2x - 1) * sqrt(3x^3 - 3x)), x)
        # the RootSum construction over L = ℚ[z]/(M) (used when the residues are not multiquadratic), called
        # directly on this example: subtracting its derivative leaves exactly -1/4
        Q, QX = Risch.Q, Risch.UPoly{Risch.Q}
        a, Fq, R1 = QX(Q[0, -3, 0, 3]), QX(Q[-1, -2, 1]), QX(Q[1])
        hq = rem(R1 * R1 * Risch.hyp_invmod(Risch.deriv(Fq)^2 * a, Fq), Fq)
        lp = Risch.hyp_quartic_decision(a, R1, Fq, Fq, hq, "u")
        @test lp isa Vector && lp[1][1] === :rootsum && Risch.frac(R1, Fq) - lp[1][5] == Risch.kconst(Q(-1, 4))
    end

    @testset "$name: dependent residues: multiquadratic residues split into classes (SI2 phase 2)" begin
        # r² = A + B√e with A² - eB² a square: r = √p₁ + (B/2p₁)√p₁√e lies in two classes d₁, d₂; residues of
        # different factors in the same class are pooled (one divisor per class)
        y = sqrt(x^3 - x)
        fs = (1 / ((x^2 - 2x - 1) * y) + 1 / (4y),                              # r = (√2 - 1)/4: classes 1, 2
              1 / ((x^2 - 2x - 1) * y) + 1 / ((x^2 + 2x - 1) * y) + 1 / (2y),  # two factors sharing classes 1, 2
              1 / ((x^2 - 2x - 1) * y) + 3 / ((x^2 + 2x - 1) * y) + 1 / y,
              (x + 1) / ((x^2 - 2x - 1) * y) + 1 / (2y),
              # Rubi's library
              x^3 / ((x^4 - 1) * sqrt(2x^8 + 1)),
              (1 - x^2) / ((1 + x^2) * sqrt(1 + x^4)),
              (1 + x^2) / ((1 - x^2) * sqrt(1 + x^2 + x^4)))
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (1.7, 2.6, 4.1)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        @test_throws Risch.NotElementary Risch.risch_integrate(1 / ((x^2 - 2x - 1) * y) + 1 / ((x^2 + 2x - 1) * y), x)
        f = x / sqrt(1 - x^4)                                                   # residues at ∞ in ℚ√-1: -atan(√(1-x⁴)/x²)/2
        F = Risch.risch_integrate(f, x)
        for a in (-0.7, 0.3, 0.8)
            @test antiderivative_ok(F, f, a, evalat)
        end
    end

    @testset "$name: degree-4 residues mixed with other residues (SI2 phase 2)" begin
        # the residue span is a direct sum (Kummer: square classes of K₁ = ℚ(√d, √e) certified mod p),
        # so each group is decided on its own
        val(F, a) = F isa Risch.IntegralWithRootSums ? F(a) : real(evalat(F, complex(a)))
        y = sqrt(3x^3 - 3x)
        f = 1 / ((x^2 - 2x - 1) * y) + 1 / ((x^2 + 2x - 1) * y) + 1 / (2y)    # two quartic pairs: two RootSums
        F = Risch.risch_integrate(f, x)
        for a in (1.7, 2.6, 4.1)
            h = 1e-5
            @test isapprox((val(F, a + h) - val(F, a - h)) / (2h), real(evalat(f, a)); rtol = 1e-5)
        end
        g4 = 1 / ((x^2 - 2x - 1) * y) + 1 / (4y)                              # elementary on its own
        for f in (g4 + 1 / ((x - 2) * y),                                      # + a class ℚ√2 of infinite order
                  g4 + 1 / ((x - 3) * y),
                  1 / ((x^2 - 2x - 1) * (x^2 + 2x - 1) * y),                   # both pairs torsion, ∫ dx/(8y) left
                  1 / ((x^2 + 1) * (x - 2) * sqrt(x^3 + 1)),                   # quartic pair + rational residues
                  1 / ((x^2 + 1) * (x^2 - 2) * sqrt(x^3 + 1)))                 # two quartic pairs
            @test_throws Risch.NotElementary Risch.risch_integrate(f, x)
        end
    end

    @testset "$name: real log arguments in 10a answers (step RL)" begin
        # t = u^(1/n) > 0: log(-w) where w < 0 on (0, ∞), log(w²)/2 where w changes sign there
        # (the log arguments stay positive at real points)
        for (f, pts) in ((1 / sqrt((x + 1) / (x + 2)), (0.5, 2.0, -3.0, -5.0)),
                         (1 / sqrt(((x + 1) / (x + 2))^3), (0.5, 2.0, -3.0)),
                         (sqrt(x) / (x - 1), (0.3, 0.6, 2.0, 5.0)),
                         (1 / (x * sqrt(x + 1)), (0.5, 2.0, -0.5)),
                         (sqrt((x + 2) / (x + 1)), (0.5, 2.0, -3.0)),
                         (1 / (x - x^(1 // 3)), (0.5, 2.0)),
                         (sqrt(x) / (x^2 - 1), (0.4, 3.0)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: real log arguments in Euler substitutions (step EL)" begin
        # real points: ψ(t) = √Q > 0 (10b) or both roots positive (10d); points on every component
        # of the domain
        for (f, pts) in ((1 / (x * sqrt(x^2 + 1)), (0.5, 2.0, -0.5, -2.0)),
                         (sqrt(x^2 + 4x + 3) / (x + 1), (1.0, -4.0)),
                         (1 / (x * sqrt(x^2 + x + 1)), (1.0, -1.0)),
                         (x / sqrt(x^2 - 3x + 2), (3.0, 0.5, -1.0)),
                         (1 / (x * sqrt(x^2 - 1)), (2.0, -2.0)),
                         (1 / (x * sqrt(x + 1) * sqrt(x + 2)), (1.0, 0.5)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: real log arguments over ℚ(√d) (step EC)" begin
        # 10c (constant field ℚ(i)(√d), real form by Step 7) and 10b QuadLogs whose ratio changes
        # sign between the components of the domain; points on both sides, real arithmetic
        for (f, pts) in ((1 / (x * sqrt(2x^2 + 3)), (0.5, 2.0, -0.5, -2.0)),
                         (sqrt(2x^2 + 3) / x, (0.5, -0.5)),
                         (1 / (x * sqrt(3 - 2x^2)), (0.5, -0.5)),
                         (1 / (x * sqrt(3x^2 + x + 2)), (0.4, -1.5, -3.0)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: real log arguments at tower levels (step TL)" begin
        # substitutions with a tower over ℚ(t) (exp(√x), exp(x)): the log arguments in ℚ(t) and
        # the QuadLogs with U, V ∈ ℚ(t) get the signs of EL; points on both sides, real arithmetic
        for (f, pts) in ((exp(sqrt(x)) + sqrt(x) / (x - 1), (0.5, 2.0)),
                         (exp(sqrt(x)) / sqrt(x) + 1 / (x - sqrt(x)), (0.5, 2.0)),
                         (1 / (x * sqrt(x + 1)) + exp(sqrt(x + 1)), (0.5, -0.5)),
                         (1 / (x * sqrt(x^2 + 1)) + exp(x), (0.5, -0.5)),
                         (1 / (x * sqrt(2x^2 + 3)) + exp(x), (0.5, -0.5)),
                         (1 / (x * sqrt(3 - 2x^2)) + exp(x), (0.5, -0.5)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: square roots of quadratics: Euler substitutions (step 10b)" begin
        # (integrand, test points inside the real domain)
        inside = (0.2, 0.45, 0.7)
        right = (1.3, 1.9, 2.6)
        cases = ((1 / sqrt(1 - x^2), inside),           # -2 atan(√(1-x²)/(x+1))  (asin)
                 (sqrt(1 - x^2), inside),
                 (x / sqrt(1 - x^2), inside),
                 (1 / sqrt(3 + 2x - x^2), inside),      # roots -1, 3: t = √Q/(x + 1)
                 (1 / sqrt(1 + x - x^2), inside),       # √C = 1: t = (√Q - 1)/x
                 (1 / sqrt(x^2 + 1), right),            # log(x + √(x²+1))  (asinh)
                 (sqrt(x^2 + 1), right),
                 (1 / sqrt(x^2 - 1), right),            # log(x + √(x²-1))  (acosh)
                 (x / sqrt(x^2 + 2x + 3), right),
                 (1 / (x * sqrt(x^2 + 4)), right),
                 (exp(sqrt(x^2 + 1)) * x / sqrt(x^2 + 1), right))   # e^√(x²+1): an exp level over ℚ(t)
        for (f, pts) in cases
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        @test_throws Risch.NotElementary Risch.risch_integrate((x^2 + 1)^(1//3), x)   # index 3 (phase 3a; Chebyshev)
        @test_throws Risch.NotElementary Risch.risch_integrate(sqrt((x^2 + 1) / (x + 1)), x)   # genus 1 (phase 3a)
    end

    @testset "$name: square roots of quadratics over ℚ(√d) (step 10c)" begin
        inside = (0.2, 0.45, 0.7)
        right = (1.3, 1.9, 2.6)
        cases = ((1 / sqrt(2 - x^2), inside),           # rational point (1, 1): stays over ℚ
                 (sqrt(2 - x^2), inside),
                 (1 / sqrt(3 - x^2), inside),           # point (0, √3) over ℚ(i)(√3): 2 atan((√Q - √3)/x)
                 (sqrt(3 - x^2), inside),
                 (x^2 / sqrt(3 - x^2), inside),
                 (1 / (x * sqrt(3 - x^2)), .-(inside)),   # log((√Q - √3)/x): argument > 0 for x < 0
                 (1 / sqrt(4x - x^2 - 1), right),       # C < 0: the vertex (2, √3)
                 (1 / sqrt(2x^2 + 3), right),           # √A = √2: (√2/2) log(√2 x + √Q)
                 (sqrt(2x^2 + 3), right),
                 (1 / ((x^2 + 1) * sqrt(2x^2 + 3)), right),
                 (1 / (x * sqrt(2x^2 + 3)), right),     # needs √3: second candidate (0, √3)
                 (exp(sqrt(3 - x^2)) * x / sqrt(3 - x^2), inside),
                 (sin(sqrt(2x^2 + 3)) * x / sqrt(2x^2 + 3), right))   # trig over ℚ(i)(√2)
        for (f, pts) in cases
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        @test_throws Risch.NotElementary Risch.risch_integrate(exp(x) * sqrt(3 - x^2), x)
        @test Risch.risch_integrate(1 / sqrt(-x^2 - 1), x) !== nothing   # never real: √-1 √(x² + 1) (step NP, tested there)
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(1 / ((x + 1) * sqrt(3 - x^2)), x)  # √2 and √3
    end

    @testset "$name: two radicands: square roots of linear polynomials (step 10d)" begin
        inside = (0.2, 0.45, 0.7)
        right = (1.3, 1.9, 2.6)
        cases = ((sqrt(x) + sqrt(x + 1), right),        # t = √x + √(x+1): x = ((t - 1/t)/2)²
                 (sqrt(x) * sqrt(x + 1), right),
                 (1 / (sqrt(x) + sqrt(x + 1)), right),
                 (1 / (sqrt(x + 1) - sqrt(x - 1)), right),
                 (sqrt(x) / sqrt(x + 1), right),
                 (1 / (sqrt(x) * sqrt(x + 1)), right),   # 2 log(√x + √(x+1))
                 (x^(3//2) * sqrt(x + 1), right),
                 (sqrt(x) / sqrt(4x + 1), right),
                 (sqrt(2x + 1) * sqrt(3x + 2), right),   # over ℚ(√6)
                 (sqrt(x) * sqrt(1 - x), inside),
                 (log(sqrt(x) + sqrt(x + 1)), right),
                 (exp(sqrt(x) + sqrt(x + 1)) * (1 / sqrt(x) + 1 / sqrt(x + 1)), right))
        for (f, pts) in cases
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        @test_throws Risch.NotElementary Risch.risch_integrate(exp(x) * sqrt(x) * sqrt(x + 1), x)
        @test Risch.risch_integrate(sqrt(x) * sqrt(-x - 1), x) !== nothing   # never real: √-1 √(x + 1) (step NP)
        @test_throws Risch.NotElementary Risch.risch_integrate(sqrt(x) * sqrt(x^2 + 1), x)  # genus 1 (step BQ)
        @test_throws Risch.NotElementary Risch.risch_integrate(sqrt(x) * cbrt(x + 1), x)   # phase 3a; Chebyshev
    end

    # symbolic constant radicals (SymEngine)
    x isa SymEngine.Basic && @testset "$name: square roots of rational constants (step 10e)" begin
        s2, s3 = sqrt(SymEngine.Basic(2)), sqrt(SymEngine.Basic(3))
        right = (1.3, 1.9, 2.6)
        inside = (0.2, 0.45, 0.7)
        cases = ((s2 * x, right),
                 (sqrt(x) * sqrt(2x), right),            # merged by SymEngine into sqrt(2)·x
                 (SymEngine.Basic(2)^(3//2) * x, right), # 2√2 x
                 (1 / (x - s2), right),
                 (sqrt(SymEngine.Basic(8)) / (x + s2), right),
                 (1 / (x^2 + s2 * x + 1), right),        # √2 atan(√2 x + 1)
                 (log(x + s2), right),
                 (exp(s2 * x), right),
                 (x * exp(s2 * x), right),
                 (sin(s2 * x), right),                   # trig over ℚ(i)(√2)
                 (exp(x) / (exp(x) + s2), right),
                 (s2 * sqrt(x), right),                  # with a radical of x (10a)
                 (s2 * sqrt(x) * sqrt(x + 1), right),    # 10d
                 (s2 * sqrt(3 - x^2), inside))           # 10c through the point (1, √2)
        for (f, pts) in cases
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        @test_throws Risch.NotElementary Risch.risch_integrate(s2 * exp(x) * sqrt(3 - x^2), x)
        # ℚ(√2, √3): opaque constants, checked numerically (step SQ)
        @test antiderivative_ok(Risch.risch_integrate(s2 * s3 * x, x), s2 * s3 * x, 0.7, evalat)
        # a cube root of a constant is taken out as a factor (step IT)
        @test iszero(SymEngine.expand(Risch.risch_integrate(cbrt(SymEngine.Basic(2)) * x, x) - cbrt(SymEngine.Basic(2)) * x^2 / 2))
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(sqrt(SymEngine.Basic(6)) * sqrt(3 - x^2), x)
    end

    @testset "$name: parametric Risch DE in towers (step 9d)" begin
        # exact: every basis element (y, c) of y' + f y = Σ cᵢ gᵢ is verified inside `prde`
        Qr = Rational{BigInt}
        hasc(sols, c) = any(s -> s[2] == Qr[c...], sols)
        T0, _ = Risch.build_tower(x^2 + 1, string(x))
        X0 = Risch.frac(Risch.xpoly(Qr))
        k0(c) = Risch.kconst(Qr(c))
        s = Risch.prde(T0, 0, k0(0), Any[k0(1) / X0, k0(1)])       # y' = c₁/x + c₂: c₁ = 0
        @test length(s) == 2 && all(p -> iszero(p[2][1]), s)
        s = Risch.prde(T0, 0, k0(2) / X0, Any[k0(3) * X0])         # weak normalisation; 1/x² homogeneous
        @test length(s) == 2 && hasc(s, (1,)) && hasc(s, (0,))
        T, t = Risch.build_tower(log(x), string(x))
        X = Risch.liftto(T, X0, 1)
        one1 = one(t)
        @test hasc(Risch.prde(T, 1, one1 / X, Any[t]), (1,))       # cancellation: (x y)' = x t
        s = Risch.prde(T, 1, zero(t), Any[one1 / X, t / X])        # ∫ (c₁ + c₂ t)/x in ℚ(x)[t]
        @test length(s) == 3 && hasc(s, (1, 0)) && hasc(s, (0, 2))
        T2, _ = Risch.build_tower(exp(exp(x)), string(x))
        θ1 = Risch.theta(T2, 1)                                     # e^x
        o2 = one(θ1)
        s = Risch.prde(T2, 1, θ1, Any[o2 / (θ1 + o2), o2, θ1 / (θ1 + o2)])
        @test length(s) == 1 && s[1][2] == Qr[1, -1, 1] && iszero(s[1][1])
        @test length(Risch.prde(T2, 1, zero(θ1), Any[θ1, o2 / θ1, Risch.liftto(T2, X0, 1)])) == 4
        # Ei answers above the base level (special_exp through the parametric RDE)
        if ti_special_ok(x)
            fs = (exp(exp(x)) / (exp(x) + 1),          # Ei(eˣ) - e⁻¹ Ei(eˣ + 1): shift from the pole
                  exp(exp(x)) * exp(x) / (exp(x) + 1), # e⁻¹ Ei(eˣ + 1)
                  x * exp(x + exp(x)),                 # x exp(eˣ) - Ei(eˣ): y = x/t
                  exp(x) * log(x),                     # eˣ log x - Ei(x) (in either tower order)
                  exp(2x) * log(x))                    # (e^(2x) log x - Ei(2x))/2
            for f in fs
                F = Risch.risch_integrate(f, x)
                for a in (1.3, 1.9, 2.6)
                    @test antiderivative_ok(F, f, a, evalat)
                end
            end
        else
            @test_skip "SpecialFunctions (expinti) are not defined for $(typeof(x))"
        end
        # no Ei form: still decided
        @test_throws Risch.NotElementary Risch.risch_integrate(x * exp(exp(x)), x)
        @test_throws Risch.NotElementary Risch.risch_integrate(exp(exp(x)) / x, x)
    end

    @testset "$name: decided non-elementary" begin
        # dilogarithm: SymEngine has no li2 (until the stand-in below), so the li2 term
        # is kept as an Expr and evaluated numerically (special-function fallback)
        F = Risch.risch_integrate(log(x) / (x + 1), x)
        @test occursin("li2", string(F))
        name == "SymEngine" && @test F isa Risch.IntegralWithRootSums &&
                                     isapprox((F(2.0 + 1e-6) - F(2.0 - 1e-6)) / 2e-6, log(2.0) / 3; rtol = 1e-5)
        @test_throws Risch.NotElementary Risch.risch_integrate(1 / (x + log(x)), x)
        @test_throws Risch.NotElementary Risch.risch_integrate(x^x, x)
        # tower is [exp(x), log(x)]: top monomial log, normal denominator, non-constant residue
        @test_throws Risch.NotElementary Risch.risch_integrate(exp(x) / (x + log(x)), x)
        # limited integration (step 9d): ∫ lc needs atan / irrational-residue logs, not c·log x; Li₂, Li₃ of x/(±i√2),
        # x/(±√2) in complex form (step LG; SymEngine has no polylog: Expr terms, evaluated numerically)
        for (g, dg) in ((log(x) / (x^2 + 2), t -> log(t) / (t^2 + 2)), (log(x)^2 / (x^2 - 2), t -> log(t)^2 / (t^2 - 2)))
            F = Risch.risch_integrate(g, x)
            @test occursin("polylog", string(F))
            name == "SymEngine" && @test F isa Risch.IntegralWithRootSums &&
                                         isapprox(real((F(2.9 + 1e-6) - F(2.9 - 1e-6)) / 2e-6), dg(2.9); rtol = 1e-5)
        end
        # (poles ±i ∈ ℚ(i): a polylogarithm, as li2 above (step DL))
        @test occursin("impolylog", string(Risch.risch_integrate(log(x) / (x^2 + 1), x)))
    end

    @testset "$name: quadratic residues inside towers (Stage 5b)" begin
        pts = (1.9, 2.6, 3.3)
        # (integrand, test points): for d > 0 the answer has log((U + √d V)/(U - √d V)), whose
        # argument is negative between the roots of U² - dV², so those cases use points outside.
        cases = ((1 / (x * (log(x)^2 + 1)), pts),              # atan(log x)
                 (1 / (exp(x) + exp(-x)), pts),                # atan(exp x)
                 (1 / (x * (log(x)^2 + 2)), pts),              # atan(log(x)/√2)/√2
                 (1 / (x * (log(x)^2 - 2)), (4.6, 5.3, 6.1)),  # log((log x - √2)/(log x + √2))/(2√2): log x > √2
                 ((log(x) + 1) / (x * (log(x)^2 + 1)), pts),   # log(log² x + 1)/2 + atan(log x): α ≠ 0
                 (exp(x) / (exp(2x) + 3), pts),                # atan(exp(x)/√3)/√3
                 (exp(x) / (exp(2x) - 2), pts),                # residues ±√2/4, d > 0: exp(x) > √2 here
                 (1 / (exp(2x) + exp(x) + 1), pts),            # α = -1/2, d = -3: exp correction from α
                 (exp(x) + 1 / (x^2 + 2), pts),                # Stage 5a term from the base, inside a tower
                 (x * exp(x) + 1 / (x^2 - 2), pts))            # x > √2 here
        for (f, as) in cases
            F = Risch.risch_integrate(f, x)
            for a in as
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: transcendental constants e, log 2, ... (Step 6)" begin
        fs = (exp(x) + exp(x + 1),                     # (1 + e) exp(x)
              x * exp(x + 1) + exp(x),                 # Risch DE over ℚ(e)(x)
              exp(x) * (1 + exp(x + 1)),               # exp(x) + e exp(2x)/2
              exp(x + 1) / (exp(x) + 1),               # residue e: e log(exp(x) + 1)
              exp(x) + exp(x + 1//2),                  # constant generator e^(1/2)
              log(x) + log(2x),                        # 2x log x - 2x + x log 2
              log(x) * log(2x),                        # ∫ log² x + log 2 ∫ log x
              log(2x) - log(x),                        # = log 2: x log 2
              log(x) / x + log(6x) / x,                # log 6 = log 2 + log 3
              2^x,                                     # 2^x / log 2: Risch DE y' + log(2) y = 1
              x * 3^x,
              1 / (x * (log(x) + log(2x))))            # log(2 log x + log 2)/2
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (1.3, 1.9, 2.6)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    # step TA: atan(u) as a primitive monomial θ' = u'/(1 + u²); non-elementary cases (dilogarithms)
    # are refused, not decided (the structure arguments are for exp/log towers)
    @testset "$name: atan (step TA)" begin
        for f in (atan(x), x * atan(x), atan(x) / (1 + x^2), atan(x)^2 / (1 + x^2), atan(x) / x^2,
                  x^2 * atan(x), atan(2x + 1), exp(atan(x)) / (1 + x^2), atan(log(x)) / x,
                  1 / ((1 + x^2) * atan(x)))
            F = Risch.risch_integrate(f, x)
            for a in (0.4, 1.1, 2.3)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        @test occursin("impolylog(2", string(Risch.risch_integrate(atan(x) / x, x)))   # step LP: Ti₂(x)
        # with log over atan in the tower, ∫ log(x)/(1 + x²)·x-terms by step DL (poles ±i)
        let F = Risch.risch_integrate(atan(x) * log(x), x)     # (repolylog: through Expr, evaluated numerically)
            @test F isa Risch.IntegralWithRootSums
            for a in (0.4, 1.1, 2.3)
                @test isapprox(real(F(a + 1e-6) - F(a - 1e-6)) / 2e-6, atan(a) * log(a); rtol = 1e-5)
            end
        end
        # (the sum is ±π/2, which the tower does not see; term by term, step LS)
        let F = Risch.risch_integrate(atan(1 / x) + atan(x), x)
            for a in (-1.7, 0.4, 2.3)
                @test antiderivative_ok(F, atan(1 / x) + atan(x), a, evalat)
            end
        end
    end

    # step AS: asin / acos (and integrands whose only radicals are √(K(1 - u²)), √K rational) by the
    # substitution u = sin t / cos t; answers in asin(u), acos(u), u and √(1 - u²), valid for -1 < u < 1
    @testset "$name: asin, acos (step AS)" begin
        for f in (asin(x), acos(x), x * asin(x), asin(x)^2, asin(x) / sqrt(1 - x^2), x * acos(x),
                  asin(x) / x^2, exp(asin(x)) / sqrt(1 - x^2), x^2 * asin(x), sqrt(1 - x^2) * asin(x),
                  1 / sqrt(1 - x^2), sqrt(1 - x^2), x^2 / sqrt(1 - x^2), 1 / sqrt(x - x^2),
                  sqrt(4 - x^2), x / sqrt(9 - 4x^2), asin(2x - 1))
            F = Risch.risch_integrate(f, x)
            for a in (0.15, 0.4, 0.7)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        for (f, s) in ((1 / sqrt(1 - x^2), "asin"), (sqrt(1 - x^2), "asin"), (1 / sqrt(x - x^2), "asin"),
                       (acos(x), "acos"))
            @test occursin(s, string(Risch.risch_integrate(f, x)))
        end
        let F = Risch.risch_integrate(asin(x) * acos(x), x)   # by parts (step AP): Q = ∫ acos, then ∫ Q/√(1 - x²)
            for a in (-0.8, 0.3, 0.9)
                @test antiderivative_ok(F, asin(x) * acos(x), a, evalat)
            end
        end
    end

    # step AC: acot(u) = atan(1/u); acsc(u) = asin(1/u), asec(u) = acos(1/u) by the reciprocal
    # substitution 1/u = sin t (cos t), answers valid for u > 1; results tidied (rational parts collected)
    @testset "$name: acot, asec, acsc (step AC)" begin
        for (f, pts) in ((acot(x), (0.4, 1.3, -0.7)), (x * acot(x), (0.4, 1.3)), (asec(x), (1.3, 2.2, 4.0)),
                         (acsc(x), (1.3, 2.2, 4.0)), (x * asec(x), (1.3, 2.2)), (asec(x) / x^2, (1.3, 2.2)),
                         (asec(2x + 1), (0.4, 1.3)), (asec(x) / (x * sqrt(x^2 - 1)), (1.3, 2.2)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        @test occursin("asec", string(Risch.risch_integrate(x * asec(x), x)))
        @test count("asec", string(Risch.risch_integrate(x * asec(x), x))) == 1      # collected
        # (the sums are π/2, not seen in the tower; term by term, step LS)
        for (f, pts) in ((acot(x) + atan(x), (0.4, 2.3)), (asec(x) + acsc(x), (1.4, 2.3)))
            F = Risch.risch_integrate(f, x)
            for a in pts
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
    end

    @testset "$name: u-substitution (step US)" begin
        fs = (cos(2x) * sqrt(4 - sin(2x)),                # u = sin 2x
              x^5 / sqrt(1 - x^6),                        # u = x⁶
              x / (sqrt(1 + x^2) * sqrt(1 + sqrt(1 + x^2))),   # u = √(1 + x²)
              sqrt(1 + 3cos(x)^2) * sin(2x),              # u = cos²x
              log(x) / (x * sqrt(1 + log(x))),            # u = log x
              sqrt(1 + sqrt(x)),                          # u = √x (x = u²)
              exp(sqrt(x)) / sqrt(x),
              sin(x) * cos(x)^5 / (1 + cos(x)^6),
              x / (1 + x^4))
        for f in fs
            F = Risch.risch_integrate(f, x)
            for a in (0.5, 0.7, 0.9)
                @test antiderivative_ok(F, f, a, evalat)
            end
        end
        if ti_special_ok(x)                               # Ei(1 + x²)/(2e)
            f = x * exp(x^2) / (1 + x^2)
            F = Risch.risch_integrate(f, x)
            @test all(a -> antiderivative_ok(F, f, a, evalat), (0.5, 0.9))
        end
        @test_throws Risch.NotElementary Risch.risch_integrate(exp(x^2) / (1 + x^2), x)  # no u fits
    end

    @testset "$name: awaiting later stages" begin
        # RootSums over ℚ, ℚ(i), ℚ(e) (steps RT, RC, RE) are tested in test_risch.jl; over ℚ(i)(e)
        # (trigonometric input with e) they are not handled, but term by term (step LS) the RootSum is over ℚ(e)
        let f = sin(x) + 1 / (x^3 + x + ℯ), F = Risch.risch_integrate(f, x)
            @test F isa Risch.IntegralWithRootSums
            for a in (0.4, 2.3)
                @test isapprox(real(F(a + 1e-6) - F(a - 1e-6)) / 2e-6, real(evalat(f, a)); rtol = 1e-6)
            end
        end
    end
end

sym_x = let; SymEngine.@vars x; x; end
run_tests(sym_x, (e, a) -> (z = SymEngine.N(SymEngine.subs(e, sym_x => a));
                            z isa Complex ? ComplexF64(z) : Float64(z)), "SymEngine")

# step SY: symbolic parameters as indeterminates of the constant field (answers for generic values).
# Each package makes its own parameter; derivatives are checked at p = 0.2, x > p.
function sy_tests(x, p, q, r, s1, s2, ev, name)
    @testset "$name: symbolic parameters (step SY)" begin
        sy_fd(F, a) = (ev(F, a + 1e-6) - ev(F, a - 1e-6)) / 2e-6
        for f in (p * x, exp(p * x), x * exp(p * x), 1 / (x + p), 1 / (x^2 - p^2), 1 / (x^2 + p^2), p / (1 + x^2),
                  sin(p * x), x * cos(p * x), log(p * x), x^p, atan(p * x), x / (x^4 + p^2), 1 / (p^2 + exp(2x)))
            F = Risch.risch_integrate(f, x)
            for a in (0.5, 0.75)
                @test isapprox(sy_fd(F, a), ev(f, a); rtol = 1e-5, atol = 1e-8)
            end
        end
        @test occursin("atan", string(Risch.risch_integrate(1 / (x^2 + p^2), x)))   # not a RootSum
        # exp(p) cannot be a constant generator, but as a factor free of x it comes out (step IT)
        let F = Risch.risch_integrate(exp(p) * x, x)
            @test isapprox(sy_fd(F, 0.5), ev(exp(p) * x, 0.5); rtol = 1e-6)
        end
        # three parameters (step PF: Henrici's fraction arithmetic made them practical)
        let f = 1 / (p * x^2 + q * x + r), F = Risch.risch_integrate(f, x)
            @test F isa Risch.IntegralWithRootSums || !isnothing(F)
        end
        # residues of a quartic over more than MAX_ROOTSUM_GENS = 4 parameters are refused
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(1 / (p * x^4 + q * x^3 + r * x^2 + s1 * x + s2), x)
    end
end
let
    SymEngine.@vars x p q r s1 s2
    sy_tests(x, p, q, r, s1, s2, (e, a) -> real(ComplexF64(SymEngine.N(SymEngine.subs(e, x => a, p => 0.2)))), "SymEngine")
end

# step SP: refused for the number of parameters (residues over more than MAX_ROOTSUM_GENS of them), a sum
# factor whose summands bring their own parameters is integrated term by term (Rubi 1.1.3.8)
@testset "a sum factor with parameters term by term (step SP)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    for f in (:((x ^ 4 * (c + d * x ^ 3 + e * x ^ 6 + f * x ^ 9)) / (a + b * x ^ 3)),
              :((x ^ 4 * (c + d * x + e * x ^ 2 + f * x ^ 3)) / (a + b * x ^ 3) ^ 2))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (-0.6, 0.4, 1.1)
            ev(e, x1) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x1))), :(a = 0.7), :(b = 1.3), :(c = 0.9),
                                                    :(d = 1.7), :(e = 0.4), :(f = 2.1), :(A = 1.2), :(B = 0.8), :(C = 1.5)), e))
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# residues of a quartic over exactly MAX_ROOTSUM_GENS = 4 parameters are refused too, before the resultant (it
# took minutes, and the subresultant chain did not finish): Rubi sample 929, after step PR
@testset "a quartic over four parameters is refused quickly" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:(1 / ((a + c * x ^ 2) ^ (3 // 2) * (d + e * x + f * x ^ 2))), :x;
                                                                build = build, lift = identity)
    # (x⁶/((a + b x² + c x⁴) √(d + e x²)), sample 1018, refused here before: step QW's roots of a + b w + c w² now, in
    # one symbol)
    let f = :(x ^ 6 / ((a + b * x ^ 2 + c * x ^ 4) * sqrt(d + e * x ^ 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for (vals, x0) in (((1.3, 0.7, 2.1, 1.1, 0.9), 0.4), ((1.3, -2.7, 0.6, 1.1, 0.9), 0.3), ((-1.3, 0.7, 2.1, 1.1, -0.9), 0.5))
            ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(t))), (:($s = $(complex(v))) for (s, v) in zip((:a, :b, :c, :d, :e), vals))...), e))
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step RB: over four parameters, only a high degree or a large RootSum polynomial is refused; small ones are
# quick and were answered before (samples 173, 392, 721: refused since the guard above was unconditional)
@testset "small residues over four parameters (step RB)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    vals = Dict(:a => 1.3, :b => 0.7, :c => 1.9, :d => 0.6, :e => 1.1)     # (logs of negative values: complex)
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, (:($k = $(complex(v))) for (k, v) in vals)..., :(x = $(complex(t)))), e))
    for f in (:(1 / ((e * x) ^ (5 // 2) * (a + b * x) * (a * c - b * c * x))),
              :((a + b * x ^ 2) ^ 2 / (x ^ (9 // 2) * (c + d * x ^ 2))),
              :((b * d + 2 * c * d * x) ^ (9 // 2) / (a + b * x + c * x ^ 2) ^ 3))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Expr
        for t in (0.3, 0.8, 1.7)
            h = 1e-6
            @test real((ev(F, t + h) - ev(F, t - h)) / 2h) ≈ real(ev(f, t)) rtol = 1e-6
        end
    end
end

# answers that were wrong (sample 206, 2228, 2230, 129): (-w)ⁿ beside wⁿ, where the tower's log(-w) = log w
# drops iπ (a factor e^(iπn) in the power); a hidden zero 1/n² + √(-1/n²)², the opaque radical's square not
# known to the field (step HZ); and step HS's α^q (1 - z)^q for α < 0 (after a shift, α = -a/b)
@testset "refused instead of wrong: (-w)ⁿ, hidden zeros; step HS for α < 0" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    I(f) = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test_throws Risch.RischNotImplemented I(:(x ^ 2 * (a + b * x) ^ n / (-a - b * x) ^ n))
    # (the hidden zeros of sin(a + log(c xⁿ) √(-1/(4n²)))², sin(a + log(x) √(-1/4))² are answered by step TZ since:
    # testset "Steps TZ, SE")
    f = :(x ^ m / (a + b * x) ^ (3 // 2))
    isdefined(Main, :_₂F₁) || Main.eval(:(const _₂F₁ = $(Risch._₂F₁)))
    hyp = Risch.HYP_ANSWERS[]
    Risch.HYP_ANSWERS[] = true
    try
        F = I(f)
        for x0 in (1.37, 2.71, -0.43, -1.63)
            ev(e, x1) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x1))), :(a = 1.13), :(b = 2.13), :(m = 3.13)), e))
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    finally
        Risch.HYP_ANSWERS[] = hyp
    end
end

# step SG: a parameter (π here) met after an opaque radical goes before it among the constant generators; in
# the other order the gcds over the nested constant field did not finish in minutes (SymPy #27957, step PR's
# integrand for (-ℓ²/8 + l²/8 - π/4)(ℓ² - l²)(l - 1) + 2(ℓ² - l²)^(3/2)(l - 1)/3, in SymJ's term order)
@testset "a parameter after an opaque radical (step SG)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    f = :(2 * (1 - l ^ 2) ^ (3 // 2) * (ℓ * l - 1) * (ℓ ^ 2) ^ (3 // 2) / 3 +
          (ℓ ^ 2 - ℓ ^ 2 * l ^ 2) * (ℓ * l - 1) * (ℓ ^ 2 * l ^ 2 / 8 - ℓ ^ 2 / 8 - π / 4))
    F = Risch.risch_integrate(f, :l; build = build, lift = identity)
    ev(e, t) = Core.eval(Main, :(let ℓ = 1.3, l = $t; $e end))
    for t in (0.2, 0.5, 0.8)
        h = 1e-5
        @test (ev(F, t + h) - ev(F, t - h)) / 2h ≈ ev(f, t) rtol = 1e-6
    end
end

# step BN for a biquadratic x⁴ + b x² + c with b/√c rational: x = c^(1/4) u gives u⁴ + γ u² + 1 over ℚ, real
# forms with √3 instead of a RootSum over the parameter field (SymPy #28657: ∫₀^∞ is 1/4 for the first)
@testset "biquadratic denominators with parameters (step BN)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, c, t) = Core.eval(Main, :(let c = $c, x = $t; $e end))
    for f in (:(1 / ((1 - 4 * π ^ 2 * x ^ 2) ^ 2 + 4 * π ^ 2 * x ^ 2)), :(1 / (c ^ 4 * x ^ 4 - c ^ 2 * x ^ 2 + 1)),
              :(x ^ 2 / (c ^ 4 * x ^ 4 + c ^ 2 * x ^ 2 + 1)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Expr
        for c in (1.7, -0.6), t in (-1.3, 0.4, 2.2)
            h = 1e-6
            @test (ev(F, c, t + h) - ev(F, c, t - h)) / 2h ≈ ev(f, c, t) atol = 1e-8
        end
    end
end

# step TW (tan(x/2) with parameters) with a rational factor of the denominator besides the one with
# parameters, cos x/(a + b cos x): the jump of 2 atan(tan(x/2))/b at x = π needs the sign of the leading
# coefficient 1 of its argument, which `csign` left undecided with parameters and no oracle (Rubi 4.2.4.2
# timed out). Checked across x = ±π, for a < b and a > b (complex logs: Re of the derivative)
@testset "tan(x/2) with parameters and a rational factor (step TW)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    for f in (:(cos(x) / (a + b * cos(x))), :((A + C * cos(x) ^ 2) / (a + b * cos(x))),
              :(cos(x) * (1 - cos(x) ^ 2) / (a + b * cos(x)) ^ 3))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for (av, bv) in ((1.0, 2.0), (2.0, 1.0)), x0 in (-2.5, -0.4, 0.7, 2.9, 4.0)
            ev(e, x1) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x1))), :(a = $(complex(av))), :(b = $(complex(bv))), :(A = 1.3), :(C = 0.6)), e))
            @test isapprox(real((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6), real(ev(f, x0)); rtol = 1e-5)
        end
    end
end

# step TW needs no count of the real poles (the answer holds between them): its Sturm sequence over
# ℚ(a, b, cos c, sin c) took minutes for Rubi sample 1910 (shifted argument, step SL)
@testset "tan(x/2) with parameters: no Sturm count (step TW)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    f = :(cos(c + d * x) ^ 3 / (a + b * tan(c + d * x) ^ 2))
    t = @elapsed F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test t < 90                          # (minutes before; about 20 s with compilation)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = $(complex(1.3))), :(b = $(complex(0.7))),
                                                :(c = $(complex(0.4))), :(d = $(complex(1.1)))), e))
    for x0 in (-2.1, 0.3, 1.9)
        @test real((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6) ≈ real(ev(f, x0)) rtol = 1e-5
    end
end

# step HT's answer with a RootSum (a quartic in tan(L/2)) waits for step RM, whose merged radicand gives logs
# and atans: Rubi sample 1826 (a RootSum since #94). Checked where the integrand is real, 0 < tan L < 2/3
@testset "a RootSum from step HT gives way to step RM's closed form" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    f = :(sqrt(tan(c + d * x)) / sqrt(2 - 3 * tan(c + d * x)))
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test F isa Expr
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(c = $(complex(0.2))), :(d = $(complex(1.0)))), e))
    for x0 in (-0.15, 0.1, 0.25)              # tan(0.2 + x) ∈ (0, 2/3)
        @test real((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6) ≈ real(ev(f, x0)) rtol = 1e-5
    end
end

# step SO: the caller's sign oracle decides the signs of parameter expressions
@testset "SymEngine: sign oracle (step SO)" begin
    SymEngine.@vars x a b
    ev(e, pt, t) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => t, a => pt[1], b => pt[2])))
    oracle(pt) = p -> (v = ev(p, pt, 0.0); abs(imag(v)) < 1e-12 ? Int(sign(real(v))) : nothing)
    function ok(F, f, pt)
        all(t -> isapprox((ev(F, pt, t + 1e-6) - ev(F, pt, t - 1e-6)) / 2e-6, ev(f, pt, t); rtol = 1e-5), (0.37, 0.61))
    end
    for (f, pt, form) in ((1 / (x^2 + a * x + b), (3, 1), "log"),   # b - a²/4 < 0
                          (1 / (x^2 + a * x + b), (1, 2), "atan"),
                          (1 / (x^2 + a), (-2, 0), "log"),          # a < 0
                          (1 / (x^2 - a), (-2, 0), "atan"),
                          (x / (x^4 + a), (-2, 0), "log"),
                          (1 / (x^3 - a), (-2, 0), ""),
                          (1 / sqrt(a * x^2 + b), (-1, 2), ""),
                          (1 / sqrt(a - x^2), (3, 0), "asin"))
        F = Risch.risch_integrate(f, x; sign = oracle(pt))
        @test ok(F, f, pt)
        @test occursin(form, string(F))
    end
    # undecided everywhere: the answer without an oracle
    f = 1 / (x^2 + a * x + b)
    @test string(Risch.risch_integrate(f, x; sign = p -> nothing)) == string(Risch.risch_integrate(f, x))
    # only the sign of a itself: the other signs are taken at a = -1, b = 2, consistently
    F = Risch.risch_integrate(1 / (x^2 - a), x; sign = p -> p == a ? -1 : nothing)
    @test occursin("atan", string(F)) && ok(F, 1 / (x^2 - a), (-1, 2))
    # 0 for an expression that is not identically 0: a special case, not treated; other answers are errors
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(1 / (x^2 + a * x + b), x; sign = p -> 0)
    @test_throws ArgumentError Risch.risch_integrate(1 / (x^2 + a * x + b), x; sign = p -> 2)
    # integrate passes the keyword on
    @test occursin("log", string(integrate(1 / (x^2 - a), x; sign = p -> p == a ? 1 : nothing)))
    # signs, as GruntzLimit takes them: facts about parameter expressions
    for (f, signs, pt, form) in ((1 / (x^2 + a), Dict(a => :negative), (-2, 0), "log"),
                                 (1 / (x^2 + a * x + b), Dict(b - a^2 / 4 => :negative), (3, 1), "log"),
                                 (1 / (x^2 + a * x + b), [4b - a^2 => :positive], (1, 2), "atan"),
                                 (1 / (x^2 + a * x + b), [a => :positive, b => :negative], (1, -2), "log"),
                                 (1 / (x^2 - a * b), [a => :negative, b => :positive], (-1, 2), "atan"))
        F = Risch.risch_integrate(f, x; signs)
        @test ok(F, f, pt)
        @test occursin(form, string(F))
    end
    @test string(integrate(1 / (x^2 + a), x; signs = Dict(a => :negative))) ==
          string(Risch.risch_integrate(1 / (x^2 + a), x; sign = p -> p == a ? -1 : nothing))
    for s in (:zero, :nonnegative, :nonpositive)
        @test_throws ArgumentError Risch.risch_integrate(1 / (x^2 + a), x; signs = Dict(a => s))
    end
    @test_throws ArgumentError Risch.risch_integrate(1 / (x^2 + a), x; signs = Dict(a => :big))
    @test_throws ArgumentError Risch.risch_integrate(1 / (x^2 + a), x; signs = Dict(sqrt(a) => :positive))
    # forms that assumed a sign without a decision now ask (PR 2 of step SO):
    # tan(x/2) with real poles decided by the oracle (it was refused); asin(x/a)′ for a < 0
    for (f, pt) in ((1 / (a + b * cos(x)), (-1, -2)), (asin(x / a)^(3 // 2) / sqrt(a^2 - x^2), (-2, 0)))
        F = Risch.risch_integrate(f, x; sign = oracle(pt))
        @test ok(F, f, pt)
    end
    # log arguments: c log(w) becomes log(-w) where the oracle says w < 0 (assumptions about x), real there
    evx(e, t) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => t)))
    let f = x / (x^2 - 1), F = Risch.risch_integrate(f, x; signs = Dict(x^2 - 1 => :negative))
        @test all(t -> abs(imag(evx(F, t))) < 1e-12 && isapprox((evx(F, t + 1e-6) - evx(F, t - 1e-6)) / 2e-6, evx(f, t); rtol = 1e-5),
                  (0.3, 0.6))
    end
    let f = 1 / (x * (1 + log(x))), F = Risch.risch_integrate(f, x; sign = p -> (v = evx(p, 0.2); Int(sign(real(v)))))
        @test all(t -> abs(imag(evx(F, t))) < 1e-12 && isapprox((evx(F, t + 1e-6) - evx(F, t - 1e-6)) / 2e-6, evx(f, t); rtol = 1e-5),
                  (0.2, 0.3))                                   # (log(-1 - log x): the inner log x is left alone)
    end
    @test string(Risch.risch_integrate(x / (x^2 - 1), x; signs = Dict(x^2 - 1 => :positive))) ==
          string(Risch.risch_integrate(x / (x^2 - 1), x))
    # the deductions: a multiple of a fact, signs of terms, products of facts' expressions
    let F = Risch.SignFacts([:a => :negative, :(b - 2) => :positive, :c => :nonzero])
        @test [Risch.facts_sign(F, t) for t in (:(-3a), :(4 - 2b), :(a^2 + 1), :((b - 2) * a), :((b - 2)^2 * a / c^2),
                                                 :(1 / (2 - b)))] == [1, -1, 1, -1, -1, -1]
        @test all(t -> Risch.facts_sign(F, t) === nothing, (:(a * b), :c, :(c^3), :(b - a^2), :(log(a))))
    end
end

# step DL: dilogarithms (PolyLog.li2). SymEngine needs a method for li2: this stand-in is what a package extension
# would provide (defined here, after the tests above that expect the MethodError of li2(term)).
import PolyLog
const DL_SYMLI2 = SymEngine.SymFunction(:li2)
PolyLog.li2(z::SymEngine.Basic) = DL_SYMLI2(z)
function dl_tests(x, name)
    @testset "$name: dilogarithms (step DL)" begin
        ev(e, a) = real(Risch.term_value(e, "x", a))       # li2 evaluated by PolyLog
        dl_fd(F, a) = (ev(F, a + 1e-6) - ev(F, a - 1e-6)) / 2e-6
        for (f, pts) in ((log(1 + x) / x, (0.3, 1.2, 2.5)), (log(x) / (1 - x), (0.3, 0.7, 2.5)),
                         (log(x) / (1 + x), (0.3, 1.5)), (log(2x + 3) / x, (0.3, 1.5)), (log(x - 2) / x, (2.5, 3.5)),
                         (log(1 + x) / x + x, (0.5, 1.5)), (log(1 + x) / (x * (x - 3)), (0.5, 1.5)))
            F = Risch.risch_integrate(f, x)
            @test occursin("li2", string(F))
            for a in pts
                @test isapprox(dl_fd(F, a), ev(f, a); rtol = 1e-6)
            end
        end
        @test string(Risch.risch_integrate(log(1 + x) / x, x)) in ("-1 * li2(-1 * x)", "-li2(-x)")
        # poles ±i ∈ ℚ(i): Re, Im Li₂ (step DL pairs); irrational poles ±i√2: Li₂ in complex form (step LG, Expr terms)
        @test occursin("impolylog", string(Risch.risch_integrate(log(1 + x) / (1 + x^2), x)))
        F = Risch.risch_integrate(log(1 + x) / (2 + x^2), x)
        @test F isa Risch.IntegralWithRootSums && occursin("polylog", string(F)) &&
              isapprox(real((F(1.3 + 1e-6) - F(1.3 - 1e-6)) / 2e-6), log(2.3) / (2 + 1.3^2); rtol = 1e-5)
    end
end
dl_tests(sym_x, "SymEngine")

# step IT: iterated integrals ∫∫ … dx dy with RootSums (y·RootSum, c(y)·RootSum), definite F(x => b)
let
    SymEngine.@vars x y
    it(f) = Risch.risch_integrate(Risch.risch_integrate(f, x), y)
    @testset "SymEngine: iterated integrals (step IT)" begin
        for (f, fac) in ((1 / (x^3 + x + 1), "y"), (y / (x^3 + x + 1), "y^2"), (exp(y) / (x^3 + x + 1), "exp(y)"),
                         (1 / (x^3 + x + 1) + y^2, "y"))
            F = it(f)
            @test F isa Risch.IntegralWithRootSums && occursin(fac, string(F))
            # ∂²F/∂x∂y = f numerically (central differences)
            val(a, b) = Risch.IntegralWithRootSums(SymEngine.subs(F.elementary, y => b),
                Any[Risch.ScaledRootSum(SymEngine.subs(r.factor, y => b), r.rs) for r in F.rootsums], "x")(a)
            h = 1e-4
            for (a, b) in ((0.5, 0.7), (1.3, 2.0))
                mixed = (val(a + h, b + h) - val(a + h, b - h) - val(a - h, b + h) + val(a - h, b - h)) / (4h^2)
                fv = real(ComplexF64(SymEngine.N(SymEngine.subs(f, x => a, y => b))))
                @test isapprox(mixed, fv; rtol = 1e-5)
            end
        end
        # roots that depend on y: the inner answer (…)/y^(2/3), a sum times y^(-2/3), term by term (step LS)
        F = it(1 / (x^3 + y))
        @test F isa SymEngine.Basic
        val2(a, b) = real(ComplexF64(SymEngine.N(SymEngine.subs(F, x => a, y => b))))
        for (a, b) in ((0.5, 0.7), (1.3, 2.0))
            h = 1e-4
            mixed = (val2(a + h, b + h) - val2(a + h, b - h) - val2(a - h, b + h) + val2(a - h, b - h)) / (4h^2)
            @test isapprox(mixed, 1 / (a^3 + b); rtol = 1e-5)
        end
        G = Risch.risch_integrate(1 / (x^3 + x + 1), x)                               # definite: F(b) - F(a)
        simp(g, a, b; n = 2000) = (hh = (b - a) / n; hh / 3 * (g(a) + g(b) + sum((isodd(k) ? 4 : 2) * g(a + k * hh) for k in 1:(n - 1))))
        @test isapprox(G(x => 2.0) - G(x => 0.0), simp(t -> 1 / (t^3 + t + 1), 0.0, 2.0); atol = 1e-10)
    end
end

# step PR: parameters in a radicand, removed by x = s u + h (Expr terms; checked numerically at sample
# parameter values)
@testset "parameters in radicands (step PR)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, vals) = Core.eval(Main, Expr(:let, Expr(:block, [Expr(:(=), k, v) for (k, v) in vals]...), e))
    for (f, avals, xs) in ((:((a ^ 2 + -1 * x ^ 2) ^ (5 // 2)), (:a => 2.0,), (0.31, 1.5)),        # apostol 39
                           (:(1 / sqrt(a ^ 2 + -1 * x ^ 2)), (:a => 2.0,), (0.31, 1.5)),           # 87
                           (:(((a + x) / (a + -1x)) ^ (1 // 2)), (:a => 2.0,), (0.31, 1.5)),        # 103
                           (:(sqrt((x + -1a) * (b + -1x))), (:a => 0.2, :b => 0.9), (0.31, 0.57)),  # 104
                           (:(1 / sqrt((x + -1a) * (b + -1x))), (:a => 0.2, :b => 0.9), (0.31, 0.57)),  # 105
                           (:(sqrt((x + -1b) * (a + -1x))), (:a => 0.9, :b => 0.2), (0.31, 0.57)),  # √κ = |σ|
                           (:(sqrt((x + -1a) / (x + a))), (:a => 2.2,), (3.1, 5.0)),   # no u ↦ -u for u/(u - 1)
                           (:(atan(sqrt((x + -1a) / (x + a)))), (:a => 2.2,), (3.1, 5.0)),
                           (:(x / sqrt(a * x + b)), (:a => 2.0, :b => 1.0), (0.31, 1.5)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in xs
            h = 1e-6
            d = (ev(F, (avals..., :x => complex(x0 + h))) - ev(F, (avals..., :x => complex(x0 - h)))) / (2h)
            @test isapprox(real(d), ev(f, (avals..., :x => x0)); rtol = 1e-5)
        end
    end
end

# step PM: parameters in a radicand with repeated factors, u = sⁿ w: Y = u^(1/n)/s, Y = ±w^(1/n) on each interval
# (Rubi 1.1.1, 1.2.1, 1.2.2: (a² + 2abx + b²x²)^(p/2) = |a + bx|ᵖ); points with a + b x < 0 check the sign
@testset "parameters in radicands with repeated factors (step PM)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.3), :(b = 0.6), :(d = 1.7), :(e = 0.4)), e))
    u = :(a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2)
    for (f, pts) in ((:(x ^ 2 * $u ^ (3 // 2)), (0.3, 1.5, -3.1)), (:(1 / $u ^ (5 // 2)), (0.3, 1.5, -3.1)),
                     (:(sqrt($u) + x * $u ^ (3 // 2)), (0.3, 1.5, -3.1)),
                     (:(((a + b * x) * (d + e * x) ^ (7 // 2)) / $u ^ (5 // 2)), (0.3, 1.5)),
                     (:(x ^ 10 * (a ^ 2 + 2 * a * b * x ^ 2 + b ^ 2 * x ^ 4) ^ (5 // 2)), (0.3, 1.5)),
                     (:(1 / sqrt((a ^ 2 + x ^ 2) ^ 3)), (-0.6, 0.3, 1.5)), (:(1 / (b * x ^ 3) ^ (3 // 2)), (0.3, 1.5)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    F = Risch.risch_integrate(:(x * $u ^ (3 // 2)), :x; build = build, lift = identity)
    @test occursin("sqrt(a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) / (a + b * x)", string(F))   # σ times F₊
end

# step LL: two linear radicands whose exponents add up to an integer in each product: one radicand
# (L₁L₂ for square roots, L₁/L₂ otherwise), then step PR (Rubi 1.1.1)
@testset "two linear radicands (step LL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.3), :(b = 0.6), :(c = 1.7), :(d = 0.4)), e))
    for f in (:(1 / ((a + b * x) ^ (3 // 4) * (c + d * x) ^ (1 // 4))), :((c + d * x) ^ (5 // 4) / (a + b * x) ^ (9 // 4)),
              :((c + d * x) ^ (1 // 3) / (a + b * x) ^ (4 // 3)), :((a + b * x) ^ (1 // 6) / (c + d * x) ^ (13 // 6)),
              :(x / (sqrt(1 - d * x) * sqrt(1 + d * x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.5)                                                # (logs of negative values: complex)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    f = :(sqrt(a + b * x) * (c + d * x) ^ (1 // 4))                      # 1/2 + 1/4 ∉ ℤ: not rewritten
    @test Risch.rewrite_two_linear(f, :x, Risch.collect_radicals(f, "x"); build = build, lift = identity) === nothing
end

# more than six parameters (MAX_PARAMS), feasible with the check at two points over ℚ(t₁, …, tₖ) (Rubi 1.2.1)
@testset "seven parameters" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    vals = (:a => 1.3, :b => 0.6, :c => 1.7, :d => 0.4, :e => 0.9, :A => 1.1, :B => -0.7, :C => 0.3)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), [Expr(:(=), k, v) for (k, v) in vals]...), e))
    for f in (:(((d + e * x) ^ 3 * (A + B * x + C * x ^ 2)) / (a + c * x ^ 2) ^ 2),
              :((A + B * x) / ((a + b * x) ^ 2 * (d + e * x) ^ 3)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.5)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# step PL: log of a parameter is a constant generator; step PQ: quadratic residue pairs over a
# parameter field written out (log or atan); step TW: tan(u/2) over parameter fields
@testset "parameters: logs, quadratic residues, tan(u/2)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, vals) = Core.eval(Main, Expr(:let, Expr(:block, [Expr(:(=), k, v) for (k, v) in vals]...), e))
    for (f, avals, xs) in ((:(x ^ n * log(a * x)), (:a => 1.4, :n => 1.7), (0.31, 1.5)),       # apostol 62
                           (:(log(a * b * x)), (:a => 1.4, :b => 0.6), (0.31, 1.5)),
                           (:(1 / (a + b * x ^ 2)), (:a => 1.4, :b => 0.6), (-0.31, 1.5)),     # apostol 90
                           (:(1 / (x ^ 2 + -1a)), (:a => 1.4,), (0.31, 0.57)),
                           (:(x / (x ^ 2 + x + a)), (:a => 1.4,), (0.31, 1.5)),
                           (:(exp(x) / (exp(2x) + a)), (:a => 1.4,), (0.31, 1.5)),
                           (:(1 / (1 + a * cos(x))), (:a => 0.4,), (0.31, 2.5)))           # apostol 141
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in xs
            h = 1e-6
            d = (ev(F, (avals..., :x => complex(x0 + h))) - ev(F, (avals..., :x => complex(x0 - h)))) / (2h)
            @test isapprox(real(d), ev(f, (avals..., :x => x0)); rtol = 1e-5)
        end
    end
end

# limited integration: Σ cⱼ wⱼ'/wⱼ - c u'/u may be a derivative in K (∫ tanh x = log(e²ˣ + 1) - x)
@testset "log coefficient up to a derivative" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(tanh(x) * log(cosh(x))), :(tanh(x) * log(cosh(x)) ^ 2))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.4, 1.3)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    @test_throws Risch.NotElementary Risch.risch_integrate(:(tanh(x) * log(sinh(x))), :x; build = build, lift = identity)
    # nested radicals: an inner radical that is not a square root falls through (was an InexactError)
    F = Risch.risch_integrate(:((1 + x ^ (1 // 4)) ^ (1 // 3) / sqrt(x)), :x; build = build, lift = identity)
    @test isapprox((ev(F, 0.5 + 1e-6) - ev(F, 0.5 - 1e-6)) / 2e-6, ev(:((1 + x ^ (1 // 4)) ^ (1 // 3) / sqrt(x)), 0.5); rtol = 1e-5)
end

# coth, sech, csch; shifts sin(x + a) (cos a, sin a opaque constants) and sin(x + π/6) (exact values)
@testset "hyperbolic reciprocals, trig shifts (step TS2)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7)), e))
    for f in (:(coth(x)), :(sech(x)), :(csch(x) ^ 3), :(x * coth(x) ^ 2), :(exp(x) * sech(exp(x))),
              :(sin(x + a) * cos(x)), :(sinh(x + a) * exp(x)), :(tan(x + a)), :(sin(x + π / 6) * cos(x)),
              :(cos(x - π / 3) / sin(x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.4, 1.3)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step KR: a radicand constant in disguise (the speed √(sin²t + cos²t) of a line integral) is its value; u = sin²t + cos²t
# as a substitution has u′ = 0 (a DivideError with SymJ terms, which cancel u′ to 0, and with Expr in the tower)
@testset "constant radicands (step KR)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    for (f, G) in ((:(sqrt(sin(t) ^ 2 + cos(t) ^ 2)), "t"), (:((5 - sin(t)) * sqrt(sin(t) ^ 2 + cos(t) ^ 2)), "5t + cos(t)"),
                   (:(sin(t) * sqrt(sin(t) ^ 2 + cos(t) ^ 2)), "-1 * cos(t)"), (:(t * sqrt(cosh(t) ^ 2 - sinh(t) ^ 2)), "1//2 * t ^ 2"))
        @test string(Risch.risch_integrate(f, :t; build = build, lift = identity)) == G
    end
    SymEngine.@vars t
    @test string(integrate((5 - sin(t)) * sqrt(sin(t) ^ 2 + cos(t) ^ 2), t)) == "5*t + cos(t)"
end

# step RM: square roots of several radicands merged into one, the answer times σ = ∏ √uᵢ/√(∏ uᵢ) = ±1: √((1 + sec x) cos x)
# = √(1 + cos x) to step HT after step RK's a^(5/2); (1 + sin x)(1 - sin x) = cos² x (step SQ). Checked where cos x > 0
@testset "merged square roots (step RM)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(c = 0.3), :(d = 1.1), :(A = 0.9), :(C = 1.3)), e))
    for f in (:((a + a * sec(x)) ^ (5 / 2) / cos(x) ^ (5 / 2)), :(sec(x) ^ (1 / 2) / sqrt(a + a * cos(x))),
              :((a + a * sin(x)) ^ (3 / 2) * (c - c * sin(x)) ^ (7 / 2)), :(1 / ((a + a * sin(x)) ^ (5 / 2) * (c - c * sin(x)) ^ (3 / 2))),
              :((A + C * cos(x) ^ 2) * sqrt(a + a * cos(x)) / cos(x) ^ (7 / 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        # (complex arithmetic, real parts: an answer may have log(-1 + tan(x/2)), log|1 - tan(x/2)| + iπ, a constant
        # apart; step RQ's parameter-free integrand for (a + a sin x)^(-5/2) (c - c sin x)^(-3/2) takes step HT)
        for x0 in (-0.4, 0.3, 6.0)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # (1 + sec x)(1 - sec x) = -tan² x ≤ 0: nowhere real. Refused while the answer for the merged √U had a sign change;
    # now a c (1 - sec²) = -a c tan², a constant times a square, by its branches (step SQ with s rational): checked over
    # two periods, in 256 bits with zero imaginary parts made +0 (complex Float64 takes sqrt(-t - 0im) on the other side)
    function evb(ex, vals)
        z = ex isa Symbol ? (haskey(vals, ex) ? vals[ex] : Core.eval(Main, ex)) : ex isa Number ? ex :
            (ex isa Expr && ex.head === :call) ?
                (ex.args[1] isa Symbol ? Core.eval(Main, ex.args[1]) : ex.args[1])(map(a -> evb(a, vals), ex.args[2:end])...) :
            Core.eval(Main, ex)
        w = Complex{BigFloat}(z)
        iszero(imag(w)) ? Complex(real(w), big(0.0)) : w
    end
    f = :(sec(x) * (a + a * sec(x)) ^ (3 / 2) * (c - c * sec(x)) ^ (3 / 2))
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    setprecision(BigFloat, 256) do
        at(t) = Dict{Symbol,Any}(:x => Complex{BigFloat}(t), :a => Complex{BigFloat}(big"0.7"), :c => Complex{BigFloat}(big"0.3"))
        h = big"1e-30"
        for k in 0:8:59
            x0 = big(-6.2) + k * big"0.211"
            fv = evb(f, at(x0))
            @test abs((evb(F, at(x0 + h)) - evb(F, at(x0 - h))) / 2h - fv) <= big"1e-18" * max(1, abs(fv))
        end
    end
end

# step MN: radicals of trigonometric monomials of one argument merged into one, the answer times σ (sample 1300, 1613,
# 1651, 1658, 2641); step PX: Σ xᵏ gₖ by parts, each gₖ x xᵏ an elliptic integral, the sum not (sample 1354, 1568, 1789).
# Checked in all four quadrants on the principal branch (complex where a radicand is negative: σ is a root of unity),
# x/csc(x)^(3/2) - x √csc(x)/3 where it is real (sin x > 0: step HT's ∫ of the coefficient holds there), the hyperbolic
# one away from tanh ≈ 1 (cancellation in the logs)
@testset "products of trig-monomial radicals (step MN), polynomial times radicals by parts (step PX)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = 0.4), :(b = 1.3), :(c = 0.7), :(d = 1.1),
                                                  :(A = 0.9), :(B = -0.6), :(C = 1.3)), e))
    all4 = (-2.5, -0.4, 0.3, 1.2, 2.0, 3.6, 5.0)
    for (f, pts) in ((:((c * sin(x)) ^ (3 / 2) / (d * cos(x)) ^ (15 / 2)), all4),
                     (:(cos(x) ^ (7 / 2) * (A + B * cos(x)) / (b * cos(x)) ^ (5 / 2)), all4),
                     (:((A + C * cos(a + b * x) ^ 2) / (cos(a + b * x) ^ (3 / 2) * (b * cos(a + b * x)) ^ (5 / 2))), all4),
                     (:(cosh(a + b * x) ^ (2 / 3) / sinh(a + b * x) ^ (2 / 3)), (-2.5, -0.4, 0.3, 1.2, 2.0)),
                     (:(cos(x) ^ (1 / 3) / sin(x) ^ (1 / 3)), all4),
                     (:(x / csc(x) ^ (3 / 2) - (1 / 3) * x * sqrt(csc(x))), (-5.0, 0.3, 2.0, 7.0)),
                     (:(x / cos(a + b * x) ^ (3 / 2) + x * sqrt(cos(a + b * x))), all4),
                     (:(-4x / (b * sqrt(tan(a + b * x))) + x ^ 2 * sqrt(tan(a + b * x)) + x ^ 2 / tan(a + b * x) ^ (3 / 2)), all4))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # x² √cos x stays refused (elliptic): step PX needs every coefficient's integral
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:(x ^ 2 * sqrt(cos(x))), :x; build = build, lift = identity)
end

# step US with u = sin x: a fractional power is not taken inside a product or quotient of factors with x,
# √(sin x/cos² x) = √(sin x)/|cos x| (it gave √(sin x)/cos x, the wrong sign where cos x < 0); a power of a
# lone factor still is. Checked where cos x < 0 too (sin x > 0: f real)
@testset "fractional powers in step US keep the sign" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0)), e))
    for f in (:(sqrt(sin(x) / cos(x) ^ 2)), :(sqrt(sin(x) * cos(x) ^ 2)), :(sin(x) ^ (3 / 2) * cos(x)), :(cos(x) / sqrt(sin(x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.5, 1.2, 2.0, 2.8)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step XL: exp(c L(u)), L = log, atanh, acoth, c ∈ ℚ, as a power (the tower refused exp of a fractional multiple of
# a logarithm; Rubi 7.3.6, 7.4.2). Checked on both sides of 0, and for acoth on both sides of the gap [-1, 1]
@testset "exp of a rational multiple of atanh, acoth, log (step XL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0)), e))
    for (f, pts) in ((:(exp(atanh(x))), (-0.7, 0.3, 0.9)), (:(exp(atanh(x) / 2) / x), (-0.7, 0.3, 0.9)),
                     (:(exp(3 * atanh(2x))), (-0.4, 0.1, 0.45)), (:(exp(acoth(x)) / x ^ 2), (-3.0, -1.5, 1.5, 4.0)),
                     (:(exp((3 // 2) * acoth(x))), (-3.0, -1.5, 1.5, 4.0)), (:(x * exp(log(x) / 3 + 1)), (0.5, 2.0)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox(real((ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6), ev(f, x0); rtol = 1e-5)
        end
    end
end

# step SL with exp(r L) beside the shifted argument L = a c + b c x (sample 2606); step HL: a hyperbolic function of
# k log(u) in a radicand, rational in uᵏ, sech^e as cosh^(-e) (sample 2607). Checked for x < 0 too (complex logs)
@testset "exp beside a shifted argument (step SL), hyperbolic functions of a logarithm (step HL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = 0.4), :(b = 1.3), :(c = 0.7)), e))
    for (f, pts) in ((:(exp(c * (a + b * x)) * sqrt(sech(a * c + b * c * x) ^ 2)), (-2.0, -0.3, 0.5, 1.7)),
                     (:(exp(2 * (a + b * x)) * sinh(a + b * x)), (-1.0, 0.5)),
                     (:(x ^ 2 / sech(2 * log(c * x)) ^ (3 / 2)), (0.3, 1.1, 2.5)),
                     (:(sinh(3 * log(x)) / sqrt(cosh(log(x) / 2) ^ 2)), (0.4, 1.5)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # x √cosh(2 log x) = √((x⁴ + 1)/2): elliptic
    @test_throws Risch.NotElementary Risch.risch_integrate(:(x * sqrt(cosh(2 * log(x)))), :x; build = build, lift = identity)
end

# step PB: a binomial radicand with parameters, a + b xⁿ (n ≥ 3), by x = |a/b|^(1/n) u (sample 453, 481, 484,
# 455, 454, 479, 574). Checked on both sides of 0, with a < b and a > b
@testset "binomial radicand with parameters (step PB)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    for f in (:((a + b * x ^ 3) ^ (1 // 3) / x ^ 8), :(1 / (x ^ 12 * (a + b * x ^ 4) ^ (1 // 4))), :(1 / (a + b * x ^ 4) ^ (5 // 4)),
              :(1 / (x ^ 2 * (a + b * x ^ 3) ^ (2 // 3))), :(x ^ 3 * (a + b * x ^ 3) ^ (2 // 3)), :(x ^ 6 * (a + b * x ^ 4) ^ (5 // 4)),
              :((c + d * x ^ 3) / (a + b * x ^ 3) ^ (16 // 3)), :((2 + b * x ^ 3) ^ (1 // 3) / x ^ 8))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for (av, bv) in ((0.7, 1.3), (1.3, 0.7)), x0 in (-0.6, 0.4, 1.1)
            ev(e, x1) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x1))), :(a = $av), :(b = $bv), :(c = 0.9), :(d = 1.7)), e))
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step SQ, u = c s²: √u/s = ±√c on each interval; with parameters in f, the two branches (sample 133-139:
# (c x²)^(3/2) (a + b x)/x after step RK's √c). Checked on both sides of 0
@testset "constant times a square, with parameters (step SQ)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = 0.7), :(b = 1.3), :(c = 1.1)), e))
    for f in (:(sqrt(x ^ 2) / (1 + c * x)), :(sqrt(x ^ 2) * (a + x)), :(((c * x ^ 2) ^ (3 / 2) * (a + b * x)) / x),
              :((x * sqrt(c * x ^ 2)) / (a + b * x)), :((a + b * x) ^ 2 / (x ^ 3 * (c * x ^ 2) ^ (3 / 2))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (-1.7, -0.3, 0.4, 2.1)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step PR with √κ written as s is (√c, not c^(1/2): two constants of the tower), and the factors free of x
# taken out of the integrand in u (√c √(1 + u²) in a denominator): sample 399, x²/((a + b x²)√(c + d x²))
@testset "parameters in a radicand and a rational factor (step PR)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = complex(0.7)), :(b = complex(1.3)),
                                                :(c = complex(1.1)), :(d = complex(0.6))), e))
    for f in (:(x ^ 2 / ((1 + 2 * x ^ 2) * sqrt(c + x ^ 2))), :(x ^ 2 / ((a + b * x ^ 2) * sqrt(c + d * x ^ 2))),
              :(x ^ 5 / ((d + b * x) ^ 2 * sqrt(a + c * x ^ 2))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (-1.7, 0.4, 2.1)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step HT: a radical refused for its radicand, of trigonometric functions of one linear argument: t = tan(L/2),
# then √(2/(1 - t²)) = Y/(1 - t²), Y² = 2(1 - t²) (step SQ without repeated factors). Checked where sec > 0
@testset "half-angle substitution in radicals (step HT)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(c = 0.3), :(d = 1.1)), e))
    for f in (:(sqrt(1 + sec(x))), :(sqrt(a + a * sec(c + d * x))), :(cos(x) ^ 3 * sqrt(a + a * sec(x))),
              :(sec(x) / sqrt(a + a * sec(x))), :((csc(x) - sin(x)) ^ (1 / 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.2, 0.9)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step SL: arguments r·(e + f x) with a parameter shift e: y = e + f x, so cos e, sin e never enter the
# constant field (with them, (c + dx)/(a - a sin(e + fx)) was refused by the residue criterion)
@testset "shifted linear arguments (step SL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(c = 1.3), :(d = 0.6), :(e = 0.4), :(f = 1.1)), e))
    for f in (:((c + d * x) / (a - a * sin(e + f * x))), :(sec(c + d * x) ^ 4 / (a + a * sin(c + d * x))),
              :(cos(c + d * x) ^ 4 / (a + a * cos(c + d * x)) ^ 5), :(sin(e + f * x) * cos(2e + 2f * x)),
              :(x * cosh(a + d * x) ^ 2), :(sin(x + a) ^ 2))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !occursin("sin(e)", string(F)) && !occursin("cos(c)", string(F)) && !occursin("cosh(a)", string(F))
        for x0 in (0.4, 1.3)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # not nested: after u = sin t, v = a + b t brings back cos((v - a)/b), which a second step SL would undo
    # (a stack overflow before); step SQ (w = √(a + b asin(c x))) now gives it with erf, Rubi's FresnelS, FresnelC
    @test occursin("erf", string(Risch.risch_integrate(:(1 / (a + b * asin(c * x)) ^ (3 / 2)), :x; build = build, lift = identity)))
end

# step PS: f homogeneous in x and a parameter: x = a u, integrate over ℚ (real forms with √3, √2, √5)
@testset "homogeneous in x and a parameter (step PS)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.7)), e))
    for f in (:(1 / (a ^ 3 + x ^ 3)), :(1 / (x ^ 2 * (a ^ 3 + x ^ 3))), :(1 / (a ^ 4 + -1 * x ^ 4)), :(x ^ 2 / (a ^ 4 + x ^ 4)),
              :(1 / (a ^ 5 + x ^ 5)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        @test !occursin("0 * log", string(F))
        for x0 in (0.4, 1.3)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step EQ: Hermite reduction on the conic y² = a before the Euler substitution: the algebraic part g √a is
# printed in x, only the remainder (P + R/D)/√a takes the substitution
@testset "Hermite reduction on the conic (step EQ)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for (f, pts, G) in ((:(x / sqrt(1 + x ^ 2)), (-0.6, 0.3, 1.6), "sqrt(1 + x ^ 2)"),
                        (:(x ^ 3 / sqrt(x ^ 2 - 1)), (1.2, 2.0, 3.1), "(2//3 + 1//3 * x ^ 2) * sqrt(x ^ 2 - 1)"),
                        (:(1 / (x ^ 2 * sqrt(1 - x ^ 2))), (0.1, 0.4, 0.9), "(-1 / x) * sqrt(1 + -1 * x ^ 2)"),
                        (:(1 / ((x ^ 2 + 1) ^ 2 * sqrt(x ^ 2 + 2))), (-0.6, 0.3, 1.6), nothing),
                        (:((1 + x) / sqrt(x ^ 2 + x + 1) + x ^ 2), (-0.6, 0.3, 1.6), nothing),
                        (:(sqrt(2 + 3x - x ^ 2) / x), (0.3, 1.2, 3.1), nothing),
                        # (a rational part with poles: one Euler substitution, no log(1 + x) beside it)
                        (:(1 / (1 + sqrt(x ^ 2 + 2x + 2))), (-0.6, 0.3, 1.6), "2 / (2 + (sqrt(x ^ 2 + 2x + 2) + x)) + log(1 + (sqrt(x ^ 2 + 2x + 2) + x))"))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        G === nothing || @test string(F) == G
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # a RootSum part with elementary part 0 adds nothing (was "+ 0 +")
    @test !occursin("+ 0 +", string(Risch.risch_integrate(:(tanh(x) / sqrt(exp(2x) + exp(x))), :x; build = build, lift = identity)))
end

# step RK: a parameter factor of every summand out of a refused radicand, (a + a sin x)^e = a^e (1 + sin x)^e (a > 0),
# then step PW for the half-angle square 1 + sin x = (cos(x/2) + sin(x/2))²
@testset "parameter factor out of a radicand (step RK)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.3), :(c = 0.4), :(d = 1.1), :(e = 0.7)), e))
    for f in (:(sqrt(a + a * sin(x))), :(sqrt(a + a * cos(x))), :(sec(x) ^ 2 / (a + a * sin(x)) ^ (3 / 2)),
              :((a ^ 2 + a ^ 2 * cos(x)) ^ (3 / 2)), :(cos(x) / sqrt(e - e * sin(x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !occursin("sqrt(a ^ 2)", string(F))
        for x0 in (0.3, 1.1)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# steps SL and IT only shift or rescale: the integral after them gets the outermost call's fallbacks (steps RK,
# HT, RM), as the integrand before them does; step IT sees the constants of the nested products step RK writes
@testset "the outermost fallbacks after steps SL and IT" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(b = 0.7), :(d = 1.3), :(e = 0.4), :(f = 1.1)), e))
    for f in (:(sqrt(sec(e + f * x)) * tan(e + f * x) ^ (5 // 2)), :(sqrt(d * sec(x)) * (b * tan(x)) ^ (5 // 2)),
              :((d * sec(e + f * x)) ^ (1 // 2) * (b * tan(e + f * x)) ^ (5 // 2)), :(cos(x) ^ (3 // 2) * (b * cos(x)) ^ (5 // 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 0.9)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step BQ4: an even quartic x⁴ + b x² + c (b² < 4c) whose residues need nested radicals: (x² ± r x + q),
# q = √c, r = √(2q - b), s = √(2q + b), atans and logs continuous on ℝ
@testset "even quartics with nested real forms (step BQ4)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    simpson(g, a, b; n = 20000) = (h = (b - a) / n; h / 3 * (g(a) + g(b) + sum((isodd(k) ? 4 : 2) * g(a + k * h) for k in 1:(n - 1))))
    for f in (:(1 / (x ^ 4 + 2x ^ 2 + 2)), :(x ^ 4 / (x ^ 8 + 4)), :((1 + x + x ^ 2 + x ^ 3) / (x ^ 4 + x ^ 2 + 3)),
              :((x ^ 5 + 1) / ((x ^ 4 - 2x ^ 2 + 2) * (x ^ 2 + 1))), :(1 / (x ^ 4 + 2x ^ 2 + 2) ^ 2))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (-2.3, -0.4, 0.37, 1.9)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
        @test isapprox(ev(F, 7.3) - ev(F, -5.0), simpson(t -> ev(f, t), -5.0, 7.3); atol = 1e-8)
    end
    for f in (:(1 / (1 + sin(x) ^ 4)), :(1 / (2 + cos(x) ^ 4)))      # continuous across periods (step 7)
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test isapprox(ev(F, 7.3) - ev(F, -5.0), simpson(t -> ev(f, t), -5.0, 7.3); atol = 1e-8)
    end
end

# step BN: a denominator λ xʲ (xⁿ + c)ᵏ whose residues need a RootSum: x = |c|^(1/n) u, integrate over ℚ
@testset "binomial denominators, x = |c|^(1/n) u (step BN)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.7), :(b = 0.6), :(A = 0.7), :(B = 1.9)), e))
    for f in (:(1 / (x ^ 3 - 2)), :(1 / (a * x ^ 3 - b)), :(x / (a * x ^ 3 - b)), :((A + B * x) / (a + b * x ^ 3)),
              :(1 / (x ^ 4 + a)), :(1 / (x ^ 3 + 2) ^ 2), :(1 / (x ^ 2 * (x ^ 3 - 2))), :(1 / (x ^ 5 + 2)), :(1 / (x ^ 6 - a)),
              :(x ^ 4 / (b - a * x ^ 3) ^ 2))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (0.4, 1.3, 2.2)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # uⁿ + 1 itself (Φ₁₆ = u⁸ + 1) stays a RootSum
    @test Risch.risch_integrate(:(1 / (x ^ 8 + a)), :x; build = build, lift = identity) isa Risch.IntegralWithRootSums
    # after a radical substitution t = (αx + β)^(1/3), the rational function of t; |c| = a³ has the root ρ = a
    # (points in the domain: a³ - b³x > 0); cosⁿ x = u (step US), then the same (Rubi 1449)
    ev2(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.7), :(b = 0.6), :(n = 2.5)), e))
    for f in (:(1 / ((2 - x) * x ^ (4 // 3))), :(1 / ((a ^ 3 - x) * x ^ (4 // 3))), :(1 / (x * (a ^ 3 - b ^ 3 * x) ^ (4 // 3))),
              :(tan(x) / (a ^ 3 - b ^ 3 * cos(x) ^ n) ^ (4 // 3)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (0.4, 0.9, 1.3)
            @test isapprox(real(ev2(F, complex(x0 + 1e-6)) - ev2(F, complex(x0 - 1e-6))) / 2e-6, ev2(f, x0); rtol = 1e-5)
        end
    end
    @test !occursin("^(1 // 3)", string(Risch.risch_integrate(:(1 / (x ^ 3 + a ^ 3 * b ^ 3)), :x; build = build, lift = identity)))
end

# step MR: radicals of functions of e^(kx), cos, sin, tan of kx, removed by a substitution
@testset "radicals of exp and trig monomials (step MR)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.7)), e))
    for f in (:(exp(x) * sqrt(9 - exp(2x))), :(exp(x / 2) / sqrt(exp(x) - 1)), :(exp(x) / sqrt(exp(2x) + a ^ 2)),
              :(tan(x) / sqrt(1 + sec(x) ^ 3)), :(sin(2x) / sqrt(9 - cos(x) ^ 4)), :(cos(x) ^ 2 / sqrt(cos(x) ^ 4 + cos(x) ^ 2 + 1)),
              :(sinh(x) / (4 * cosh(x) ^ 2 - 9) ^ (5 // 2)), :((5 * cos(x) ^ 2 + sin(x) ^ 2) ^ (5 // 2) * cos(x)),
              :(sin(x) / (5 * cos(x) ^ 2 - 2 * sin(x) ^ 2) ^ (7 // 2)), :(sqrt(1 + tanh(4x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 0.9)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, real(ev(f, complex(x0))); rtol = 1e-5)
        end
    end
end

# term types that simplify what is built (SymJ distributes numbers over sums): the u-substitution maps
# u to the variable on the generators, not by finding u in the printed constant (apostol 55)
@testset "u-substitution independent of the term type's simplification" begin
    function distributing(op, args...)
        if op === (*) && length(args) == 2 && args[1] isa Number && args[2] isa Expr &&
           args[2].head === :call && args[2].args[1] === :+
            return Expr(:call, :+, (Expr(:call, :*, args[1], t) for t in args[2].args[2:end])...)
        end
        Expr(:call, nameof(op), args...)
    end
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    f = :(sqrt(1 + 3 * cos(x) ^ 2) * sin(2x))
    F = Risch.try_usub(f, :x; build = distributing, lift = identity, verify = true)
    @test F !== nothing
    for x0 in (0.31, 0.57)
        @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
    end
end

# constants built with `maketerm`, kept exact (not the `u(value, :)` placeholder; callable term types such
# as SymJ fell back to floats with it)
@testset "exact constants built with maketerm" begin
    SymEngine.@vars x
    F = Risch.integrate(exp(-x ^ 2), x)
    @test occursin(r"sqrt\((π|pi)\)", string(F))
    @test !occursin("sqrt(1)", string(F))
end

# SymJ's terms are not `Function`s since SymJ #310, but are symbolic terms still (cos(1) kept, not a float); a stand-in
# module of that name (SymJ is not a test dependency)
module SymJ
struct Sym end
end
module OtherTerms
struct T end
struct U end
end
Risch.symbolic_term_type(::Type{OtherTerms.U}) = true       # a package's own symbolic term type, by the trait
@testset "symbolic term types: Functions, SymJ's terms, the trait" begin
    @test Risch.symbolic_term(SymJ.Sym())
    @test Risch.symbolic_term(sin)
    @test !Risch.symbolic_term(1) && !Risch.symbolic_term(:x) && !Risch.symbolic_term(:(x + 1))
    SymEngine.@vars x
    @test !Risch.symbolic_term(x)
    @test !Risch.symbolic_term(OtherTerms.T())
    @test Risch.symbolic_term(OtherTerms.U())
end

# H3 (b > 0, ₁F₁; x = eᵘ for log x) and H4 (xˢ sin, cos by ₁F₂); like Si/Ci terms added
@testset "₁F₁, ₁F₂ answers; collected Si/Ci (phase 6 H3, H4)" begin
    Risch.HYP_ANSWERS[] = true
    try
        build(op, args...) = Expr(:call, nameof(op), args...)
        ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(n = 0.7)), e))
        Main.eval(:(const _₁F₁ = $(Risch._₁F₁)))      # (from RischIntegrate: not a test dependency)
        for f in (:(1 / log(x) ^ (n + 1)), :(x ^ n * exp(2x)), :(exp(x) / x ^ n), :(x ^ (1 // 3) * exp(3x)),
                  :(x ^ (1 // 2) * sin(x)), :(cos(2x) / x ^ (1 // 3)), :(3 * x ^ (5 // 2) * cos(x) + x * exp(x)))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            d(x0) = F isa Risch.IntegralWithRootSums ? (F(x0 + 1e-6) - F(x0 - 1e-6)) / 2e-6 :
                    (ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6
            for x0 in (1.5, 4.0)
                @test isapprox(real(d(x0)), ev(f, x0); rtol = 1e-6)
            end
        end
        # symbolic exponents with sin, cos (Expr pFq terms); Shi, Chi
        Main.eval(:(const pFq = $(Risch.pFq); const sinhint = $(Risch.sinhint); const coshint = $(Risch.coshint)))
        for f in (:(x ^ n * sin(x)), :(cos(2x) / x ^ n), :(x ^ n * cos(x) + x * sin(x)),
                  :(sinh(x) / x), :(cosh(3x) / x + sinh(x) / x), :(sinh(2x) / x ^ 2))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            for x0 in (0.5, 2.0)
                @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
            end
        end
        @test string(Risch.risch_integrate(:(sinh(x) / x), :x; build = build, lift = identity)) == "sinhint(x)"
        @test string(Risch.risch_integrate(:(sin(x) / x), :x; build = build, lift = identity)) == "sinint(x)"
        @test occursin("2 * cosint(2x)", string(Risch.risch_integrate(:(sin(2x) / x ^ 2), :x; build = build, lift = identity)))
    finally
        Risch.HYP_ANSWERS[] = false
    end
end

# step EH: e^(ax) R(cos bx, sin bx) by partial fractions in E = e^(ibx), Re ₂F₁(k, s; s + 1; E/r) (Rubi 1539-1543)
@testset "e^(ax) R(cos, sin) with ₂F₁ terms (step EH)" begin
    Risch.HYP_ANSWERS[] = true
    try
        build(op, args...) = Expr(:call, nameof(op), args...)
        ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.3)), e))
        Main.eval(:(const rehyp2f1 = $(Risch.rehyp2f1); const imhyp2f1 = $(Risch.imhyp2f1)))
        for f in (:(exp(x) / (1 + cos(x))), :(exp(x) / (1 - cos(x))), :(exp(x) / (1 + sin(x))), :(exp(x) / (1 - sin(x))),
                  :(exp(a * x) / sin(x) ^ 2), :(exp(x) * (1 + sin(x)) / (1 - cos(x))), :(exp(x) * tan(x) ^ 2),
                  :(exp(a * x) / cos(x) ^ 3), :(exp(-2x) * cot(x)), :(exp(a * x) * tan(x) ^ 3))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            @test occursin("hyp2f1", string(F))
            for x0 in (0.3, 1.1, 2.5)
                @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
            end
        end
        # poles off ℚ(i) (E² + 4E + 1): not handled
        @test_throws Risch.NotElementary Risch.risch_integrate(:(exp(2x) / (2 + cos(x))), :x; build = build, lift = identity)
    finally
        Risch.HYP_ANSWERS[] = false
    end
end

# step PR with √(∓D/A) not in the parameter field: an opaque constant (as √(2h), cos a)
@testset "parameter radicands with opaque square roots" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    vals = Expr(:block, :(h = 1.3), :(alpha = 0.4), :(epsilon = 0.3), :(k = 0.2), :(a = 1.7), :(e = 0.5))
    ev(ex, x0) = Core.eval(Main, Expr(:let, Expr(:block, vals.args..., :(r = $x0), :(x = $x0)), ex))
    for (f, v) in ((:(1 / sqrt(2 * h * r ^ 2 - alpha ^ 2)), :r), (:(1 / (r * sqrt((2 * h * r ^ 2 - alpha ^ 2) - epsilon ^ 2))), :r),
                   (:(1 / (r * sqrt((2 * h * r ^ 2 - alpha ^ 2) - 2 * k * r))), :r),
                   (:(r / sqrt((2 * e * r ^ 2 - alpha ^ 2) - 2 * k * r)), :r), (:(exp(x) / sqrt(exp(2x) - a ^ 2)), :x))
        F = Risch.risch_integrate(f, v; build = build, lift = identity)
        for x0 in (2.0, 3.5)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, real(ev(f, complex(x0))); rtol = 1e-5)
        end
    end
end

# step PW: radicands that are perfect powers at a finer monomial (1 + sin x = (cos(x/2) + sin(x/2))², eˣ)
@testset "perfect-power radicands at half angles (step PW)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:((1 + sin(x)) ^ (1 // 2)), :((1 - cos(x)) ^ (1 // 2)), :(sqrt(1 + sin(2x))), :(1 / sqrt(1 + cos(2x))),
              :(1 / (1 - cos(3x)) ^ (3 // 2)), :(cos(x / 3) ^ 3 / sqrt(exp(x))), :((sin(x / 2) + cos(x / 2)) / exp(x) ^ (1 // 3)),
              :(x * sqrt(1 + cos(x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.1, 2.5, -0.7)               # (on both sides of sign changes of the half-angle root)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, real(ev(f, complex(x0))); rtol = 1e-5)
        end
    end
end

# step MR: Bioche's three substitutions together (a piece for each), after the shift x = y + π/4 that turns
# sin 2x into cos 2y
@testset "√(sin 2x): split by Bioche's involutions, shifted by π/4" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(sin(x) / sqrt(sin(2x))), :(cos(x) / sqrt(sin(2x))), :(sqrt(sin(2x)) * sin(x)),
              :((cos(x) - sin(x)) * sqrt(sin(2x))), :(sin(x) ^ 7 / sin(2x) ^ (7 // 2)), :(1 / (sin(x) * sin(2x) ^ (3 // 2))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 0.7)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step NR: an innermost radical of a linear radicand removed by u = (ax + b)^(1/Q)
@testset "nested radicals over a linear radicand (step NR)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(sqrt(1 + x) / (x + sqrt(1 + sqrt(1 + x)))), :(1 / (x - sqrt(1 + sqrt(1 + x)))),
              :(x / (x + sqrt(1 - sqrt(1 + x)))), :(sqrt(1 + (2x + 1) ^ (1 // 3))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.31, 2.0)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, real(ev(f, complex(x0))); rtol = 1e-5)
        end
    end
end

# step PR with a RootSum over ℚ(a): scaled by the parameter (x = a u, a^(1/3) an opaque constant)
@testset "parameter radicands scaled by a parameter" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(c = 1.3)), e))
    for f in (:(x ^ -1 * (x - a) ^ (1 // 3)), :(x * (c + x) ^ (1 // 3)), :((a + x) ^ (2 // 3) / x ^ 2))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (1.5, 3.0)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, real(ev(f, complex(x0))); rtol = 1e-5)
        end
    end
end

# ∫ erf(ax + b) by parts; several radicands with a linear one: u = √(linear) (step NR)
@testset "erf by parts; products of linear radicals" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7 + 0im), :(b = 1.3 + 0im),
                                                       :(c = 0.4 + 0im), :(d = 2.1 + 0im)), e))
    Main.eval(:(using SpecialFunctions: erf, erfi))
    for f in (:(erf(x)), :(erf(x + a)), :(3 * erf(2x - 1) + x), :(erfi(x / 2)),
              :(sqrt(a + b * x) * sqrt(c + d * x)), :(1 / (sqrt(a + x) * sqrt(c + x))), :(sqrt(x + 1) / sqrt(x + 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.5, 2.0)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, real(ev(f, complex(x0))); rtol = 1e-5)
        end
    end
end

# u = sech x, cos x, … with the other functions of the same argument in U (tanh² = 1 - U²); step PL: a power
# of one parameter quadratic by linearity after x = s u + h
@testset "trig/hyperbolic u-substitution; parameter quadratic powers (step PL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(tanh(x) ^ 5 * sech(x) ^ (3 // 4)), :(sin(x) ^ 3 * cos(x) ^ (1 // 3)), :(tan(x) ^ 3 * sec(x) ^ (5 // 2)),
              :(sinh(x) ^ 3 / cosh(x) ^ (1 // 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 0.9)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, real(ev(f, complex(x0))); rtol = 1e-5)
        end
    end
    for vals in ((:a => 1.3, :b => 0.4, :c => 0.9, :b1 => 0.7, :c1 => 1.1), (:a => 0.3, :b => 1.4, :c => 0.9, :b1 => 0.7, :c1 => 1.1))
        evp(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, [Expr(:(=), k, complex(v)) for (k, v) in vals]..., :(x = $x0)), e))
        for f in (:((b1 + c1 * x) / (a + 2 * b * x + c * x ^ 2) ^ 4), :(x ^ 2 / (x + a) ^ 3), :(1 / (a * x ^ 2 + b) ^ 3))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            for x0 in (0.31, 2.0)
                @test isapprox(real(evp(F, x0 + 1e-6) - evp(F, x0 - 1e-6)) / 2e-6, real(evp(f, x0)); rtol = 1e-5)
            end
        end
    end
end

# √(K - |α| x²) with √K or the scale irrational (7 - 2x², 3 - x²): step PR with opaque constant radicals,
# asin answers (was refused, or a long Euler substitution)
@testset "√(7 - 2x²): asin with irrational scales" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(sqrt(7 - 2 * x ^ 2)), :(1 / sqrt(7 - 2 * x ^ 2)), :(sqrt(3 - x ^ 2)), :(x ^ 2 / sqrt(7 - 2 * x ^ 2)),
              :(sqrt(5 + 4x - 3 * x ^ 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("asin", string(F))
        for x0 in (0.4, 1.1)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# Step 8a at a log level with several factors: the factors θ - r with r constant split off, each by the usual log
# part or as Ei; the rest by the usual log part (Rubi 221)
@testset "Ei terms split off at a log level (Step 8a)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(import SpecialFunctions))
    # (log(-x + log x) is evaluated as log|u| + iπ: expinti on the real part of its real arguments)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(expinti = z -> SpecialFunctions.expinti(real(z)))), e))
    for f in (:(((2 * log(x) ^ 2 - log(x)) - x ^ 2) / (log(x) ^ 3 - x ^ 2 * log(x))), :(x / (log(x) * (log(x) + 2))),
              :(1 / (log(x) * (log(x) + 1))), :((log(x) ^ 2 + x) / (log(x) * (log(x) - 1) * (log(x) ^ 2 + x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("expinti", string(F))
        for x0 in (1.5, 2.7, 3.3)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # a factor θ - x whose residue is not constant: still not elementary, and no Ei
    @test_throws Risch.NotElementary Risch.risch_integrate(:((1 + log(x)) / (log(x) * (log(x) - x))), :x;
                                                           build = build, lift = identity)
end

# step DL over a parameter field: a dilogarithm for a pole that depends on parameters (Rubi 1597)
@testset "dilogarithms with parameter poles" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const li2 = $(Risch.li2)))
    for (f, vals) in ((:(log(x) / (a + b * x)), (:a => 1.3, :b => 0.7)), (:(log(x) / (a + b * x)), (:a => 0.3, :b => 2.7)),
                      (:(log(1 + x) / (x + a)), (:a => 2.5,)), (:(log(x) / (x - a)), (:a => 0.6,)))
        ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, [Expr(:(=), k, v) for (k, v) in vals]..., :(x = $x0)), e))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("li2", string(F))
        for x0 in (0.4, 1.7)
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step CL: ∫ x·R(sin, cos) by parts with Clausen's function (Rubi 216, 1486, 1487)
@testset "x·trig by parts: Clausen's function (step CL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const clausen2 = $(Risch.clausen2)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(x * tan(x)), :(x * sin(x) ^ 3 / cos(x)), :(x * sin(x) ^ 3 / cos(x) ^ 3), :(1 + x * tan(x) + tan(x) ^ 2),
              :(x / sin(x)), :(x * cot(2x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("clausen2", string(F))
        for x0 in (0.3, 1.1, 2.0, -0.7, 4.0)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    @test isapprox(Risch.clausen2(π / 3), 1.0149416064096536; rtol = 1e-12)
end

# step CL for xᵖ·R, p ≥ 2: Clausen functions Cl_m (Rubi 392, 393; through step AT, 208)
@testset "xᵖ·trig by parts: Clausen functions Cl_m (step CL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const clausen = $(Risch.clausen)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    # 5-point stencil: the answers are O(1) where the integrand is small (x³ tan⁶ x at 0.3)
    fd(F, x0, h = 1e-3) = (-ev(F, x0 + 2h) + 8ev(F, x0 + h) - 8ev(F, x0 - h) + ev(F, x0 - 2h)) / (12h)
    for f in (:(x ^ 2 * tan(x)), :(x ^ 3 * tan(x)), :(x ^ 2 / sin(x)), :(x ^ 2 * tan(x) ^ 3), :((x ^ 2 + x) * cot(x)),
              :(x ^ 3 * tan(x) ^ 4), :(x ^ 3 * tan(x) ^ 6),
              :(atan(x) ^ 2 * sqrt(1 + x ^ 2)), :(atan(x) ^ 2 / x), :(x * atan(x) ^ 2 / (1 + x ^ 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("clausen(3,", string(F))
        for x0 in (0.3, 1.1, 2.0, -0.7, 4.0)
            @test isapprox(fd(F, x0), ev(f, x0); rtol = 1e-6, atol = 1e-9)
        end
    end
    @test isapprox(Risch.clausen(3, 0.0), 1.2020569031595942; rtol = 1e-12)    # ζ(3)
    @test isapprox(Risch.clausen(4, π / 2), 0.9889445517411053; rtol = 1e-12)  # Dirichlet β(4)
    @test isapprox(Risch.clausen(2, 1.3), Risch.clausen2(1.3); rtol = 1e-12)
    @test isapprox(Risch.clausen(1, 1.3), -log(2sin(0.65)); rtol = 1e-12)
    # without a method for clausen: the special-function fallback through Expr
    SymEngine.@vars x
    F = integrate(x ^ 2 * tan(x), x)
    @test F isa Risch.IntegralWithRootSums && occursin("clausen(3", string(F))
end

# step CL with roots of the denominator off the unit circle: Re, Im Liₘ(ρ e^(iφ)), ρ < 1
@testset "xᵖ·trig by parts: roots off the unit circle (step CL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const repolylog = $(Risch.repolylog)))
    Main.eval(:(const impolylog = $(Risch.impolylog)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    fd(F, x0, h = 1e-3) = (-ev(F, x0 + 2h) + 8ev(F, x0 + h) - 8ev(F, x0 - h) + ev(F, x0 - 2h)) / (12h)
    for f in (:(x / (5 + 4cos(x))), :(x / (5 - 3cos(2x))), :(x / (5 + 3sin(x))), :(x ^ 2 / (5 + 4cos(x))),
              :(x / (5 - 4cos(x)) ^ 2), :(x ^ 3 / (5 + 4sin(x))), :(x * cos(x) / (5 + 4cos(x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("repolylog(2,", string(F))
        for x0 in (0.3, 1.7, -2.4, 5.0)
            @test isapprox(fd(F, x0), ev(f, x0); rtol = 1e-6, atol = 1e-9)
        end
    end
    @test isapprox(Risch.repolylog(2, 1 / 2, 0.0), π ^ 2 / 12 - log(2) ^ 2 / 2; rtol = 1e-12)   # Li₂(1/2)
    @test isapprox(Risch.impolylog(1, 0.4, 1.3), atan(0.4sin(1.3) / (1 - 0.4cos(1.3))); rtol = 1e-12)
    @test isapprox(Risch.repolylog(3, 1.0, 0.7), Risch.clausen(3, 0.7); rtol = 1e-10)
    SymEngine.@vars x
    F = integrate(x / (5 + 4cos(x)), x)
    @test F isa Risch.IntegralWithRootSums && occursin("repolylog(2", string(F))
end

# step AP: ∫ P(x) atan(g) by parts (Rubi 206); step CL for R(θ^g) in y = g x (x/(1 + 3 sin² x))
@testset "P(x) atan(g) by parts (step AP)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const repolylog = $(Risch.repolylog)))
    Main.eval(:(const impolylog = $(Risch.impolylog)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    fd(F, x0, h = 1e-3) = (-ev(F, x0 + 2h) + 8ev(F, x0 + h) - 8ev(F, x0 - h) + ev(F, x0 - 2h)) / (12h)
    for f in (:(atan(2tan(x))), :(x * atan(2tan(x))), :(atan(tan(x) / 3)), :(x / (1 + 3sin(x) ^ 2)),
              :(x / (5 + 4cos(2x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("repolylog(2,", string(F))
        for x0 in (0.3, 1.2, 2.4, -0.9)
            @test isapprox(fd(F, x0), ev(f, x0); rtol = 1e-6, atol = 1e-9)
        end
    end
    SymEngine.@vars x
    F = integrate(atan(2tan(x)), x)
    @test F isa Risch.IntegralWithRootSums && occursin("repolylog(2", string(F))
end

# step CL with roots off the axes, u = e^(iβ) ∈ ℚ(i): φ = kx - β, β = atan(im/re) (+ π); with step AT, atan(u)/(x + c)
@testset "xᵖ·trig by parts: roots off the axes (step CL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const clausen = $(Risch.clausen)))
    Main.eval(:(const clausen2 = $(Risch.clausen2)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    fd(F, x0, h = 1e-3) = (-ev(F, x0 + 2h) + 8ev(F, x0 + h) - 8ev(F, x0 - h) + ev(F, x0 - 2h)) / (12h)
    for f in (:(x / (4 + 5cos(x))), :(x ^ 2 / (4 + 5cos(x))), :(atan(x) / (x + 2)), :(atan(x - 1) / (x + 1)),
              :(atan(2x) / (x + 3)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("atan(", string(F)) && occursin("clausen2(", string(F))
        for x0 in (0.3, 1.2, 2.3, -0.9, 7.1)
            @test isapprox(fd(F, x0), ev(f, x0); rtol = 1e-6, atol = 1e-9)
        end
    end
    # in θ and in θ^g (y = 2x), the shorter kept: ∫ x tan x in cos 2x, two terms
    let F = string(Risch.risch_integrate(:(x * tan(x)), :x; build = build, lift = identity))
        @test occursin("cos(2x)", F) && !occursin("sin(x)", F)
    end
end

# real form at a trig level: with a pole at Θ = -1 (Θ = 1), Θ = θ^g, a rational function of tan(gw/2) (cot(gw/2))
# when shorter than the Fourier form (∫ tan² x = tan x - x)
@testset "trig answers in tan, cot (real form)" begin
    SymEngine.@vars x
    ev(e, a) = Float64(SymEngine.N(SymEngine.subs(e, x => a)))
    for (f, has) in ((tan(x)^2, "tan(x)"), (tan(x)^4, "tan(x)^3"), (cot(x)^4, "cot(x)^3"), (sec(x)^2, "tan(x)"),
                     (1 / sin(x)^2, "cot(x)"), (tan(x) * sec(x)^6, "tan(x)^6"), (x * tan(x)^2, "tan(x)"),
                     (1 / (1 + cos(x))^2, "tan((1/2)*x)^3"), (cot(x)^3 * csc(x)^4, "cot(x)^6"))
        F = integrate(f, x)
        s = string(F)
        @test occursin(has, s) && !occursin("sin(2*x)", s) && !occursin("cos(4*x)", s)
        for a in (0.3, 1.1, 2.0)
            @test isapprox((ev(F, a + 1e-6) - ev(F, a - 1e-6)) / 2e-6, ev(f, a); rtol = 1e-5)
        end
    end
    @test string(integrate(tan(x)^2, x)) == "-x + tan(x)"
    # inside the asin / atan substitutions, tan and cot of the new variable map back to radicals
    @test !occursin("cot(", string(integrate(asin(x) / (x^2 * sqrt(1 - x^2)), x)))
end

# step LP: ∫ logʲ(x) L(w x)/x by parts, L = atan, log(a + b x) or li2 (Rubi 207)
@testset "logʲ(x)·polylog(w x)/x by parts (step LP)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const repolylog = $(Risch.repolylog)))
    Main.eval(:(const impolylog = $(Risch.impolylog)))
    Main.eval(:(const li2 = $(Risch.li2)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    fd(F, x0, h = 1e-4) = (-ev(F, x0 + 2h) + 8ev(F, x0 + h) - 8ev(F, x0 - h) + ev(F, x0 - 2h)) / (12h)
    for (f, has) in ((:(atan(x) / x), "impolylog(2,"), (:(atan(x) * log(x) / x), "impolylog(3,"),
                     (:(atan(x) * log(x) ^ 2 / x), "impolylog(4,"),
                     (:(5atan(x / 2) * log(x) / (3x)), "impolylog(3,"), (:(log(x) * log(1 + x) / x), "repolylog(3,"),
                     (:(log(x) ^ 3 * log(2 + x) / x), "repolylog(5,"), (:(li2(x) / x), "repolylog(3,"),
                     (:(log(x) * li2(x / 2) / x), "repolylog(4,"))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin(has, string(F))
        for x0 in (0.31, 0.45, 0.8, 1.7, 4.2)
            @test isapprox(fd(F, x0), real(ev(f, x0)); rtol = 1e-6, atol = 1e-9)   # (li2(x) is complex for x > 1)
        end
    end
    @test isapprox(Risch.impolylog(2, 1.0, π / 2), 0.915965594177219; rtol = 1e-12)   # Ti₂(1) = Catalan's G
    @test isapprox(Risch.repolylog(3, -1.0, 0.0), -3 / 4 * 1.2020569031595942; rtol = 1e-12)
    SymEngine.@vars x
    F = integrate(atan(x) * log(x) / x, x)
    @test F isa Risch.IntegralWithRootSums && occursin("impolylog(3", string(F))
end

# step RC: u = x + s/x for √P, P(x) = x² S(x + s/x) (palindromic quartic with parameters, Rubi 1347); σ = √P/(x √S(u))
# keeps the answer right for x < 0 (parameters at values with the signs of a = 1, b = 2)
@testset "reciprocal substitution u = x + s/x (step RC)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    vals = Dict{Symbol,Any}(:a => 0.5 + 0im, :b => 1.5 + 0im)
    subst(e) = e isa Symbol ? get(vals, e, e) : e isa Expr ? Expr(e.head, map(subst, e.args)...) : e
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $(complex(x0))), subst(e)))
    for (f, pts) in ((:((1 - x ^ 2) / ((1 + 2 * a * x + x ^ 2) * sqrt(1 + 2 * a * x + 2 * b * x ^ 2 + 2 * a * x ^ 3 + x ^ 4))),
                      (0.5, 2.0, -0.5, -2.0)),
                     (:((x ^ 2 - 1) / ((x ^ 2 + a * x + 1) * sqrt(x ^ 4 + a * x ^ 3 + b * x ^ 2 + a * x + 1))), (0.5, 2.0, -0.5)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox(real(ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, real(ev(f, x0)); rtol = 1e-6)
        end
    end
end

# step DL with real poles in ℚ(√d) (`DilogQuadTerm`) and logs of products of linear factors (step LF): after the
# substitutions for √(1 + x), √(x² + 1), √(1 + √(1 + x)) (Rubi 181, 182); step AP with log²
@testset "dilogarithms: poles in ℚ(√d), logs of products (steps DL, LF)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const li2 = $(Risch.li2)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for (f, pts) in ((:(log(x - 1) / (x ^ 2 - 2)), (1.2, 3.0)), (:(log(x ^ 2 - 1) / (x ^ 2 - 2)), (1.2, 3.0)),
                     (:(log(x ^ 2 - 1) / x), (1.5, 3.0)), (:(log(x ^ 2 - 1) / (x - 1)), (1.5, 3.0)),
                     (:(log(x ^ 2 - 1) / (x ^ 2 * (x ^ 2 - 2))), (1.5, 3.0)), (:(log(x) / (x * sqrt(1 + x))), (0.5, 2.0)),
                     (:(log(x) / (x * sqrt(x ^ 2 + 1))), (0.5, 2.0)), (:(log(x) * sqrt(x ^ 2 + 1) / x), (0.5, 2.0)),
                     (:(log(1 + x) / (x * sqrt(1 + sqrt(1 + x)))), (0.5, 2.0)),
                     (:((log(1 + x) / x) * sqrt(1 + sqrt(1 + x))), (0.5, 2.0)),
                     (:(x * log(x) ^ 2 / sqrt(x ^ 2 + 1)), (0.5, 2.0)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("li2", string(F))
        for x0 in pts
            @test isapprox(real(ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # logs of quadratics with real roots in ℚ(√d) (log(x² + x - 1) = log(x - r₊) + log(x - r₋)), and poles of order
    # ≥ 2 moved by parts (θ c/(x - c)ʲ): log² by step AP, after t = √(1 + x) (Rubi 204)
    for (f, pts) in ((:(log(x ^ 2 - 2) / (x ^ 2 - 2)), (1.7, 3.2, 4.5)), (:(log(x ^ 2 + x - 1) ^ 2), (0.9, 1.7, 3.2)),
                     (:(log(x ^ 2 + x - 1) ^ 2 / x ^ 3), (0.9, 1.7, 3.2)),
                     (:(log(x ^ 2 - x - 1) / (x * (x - 3))), (1.9, 2.5, 4.5)), (:(log(x + 1) ^ 2 / x ^ 3), (0.3, 0.8, 2.5)),
                     (:(log(x + sqrt(1 + x)) ^ 2 / (1 + x) ^ 2), (0.9, 1.7, 3.2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("li2", string(F))
        for x0 in pts
            @test isapprox(real(ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # logs of quadratics with complex roots α ± iβ, poles at those roots (step DC): real forms with Re, Im Li₂, continuous
    # on ℝ; u = sinh x for a function of cosh² x times cosh x (Pythagorean u-substitution, Rubi 201, 202)
    Main.eval(:(const repolylog = $(Risch.repolylog); const impolylog = $(Risch.impolylog)))
    for f in (:(log(x ^ 2 + 2) / (x ^ 2 + 2)), :(log(x ^ 2 + 1) / (x ^ 2 + 1)), :(log(x ^ 2 + 2) ^ 2), :(log(x ^ 2 + x + 1) ^ 2),
              :(x * log(x ^ 2 + x + 1) / (x ^ 2 + x + 1)), :(x ^ 2 * log(x ^ 2 + 2) ^ 2),
              :(log(1 + cosh(x) ^ 2) ^ 2 * cosh(x)), :(log(sinh(x) + cosh(x) ^ 2) ^ 2 * cosh(x)), :(log(2 - sin(x) ^ 2) * cos(x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (-1.3, 0.4, 1.9)
            @test isapprox(real(ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # (a double pole with residue 0: by parts only, elementary)
    for (f, x0) in ((:(log(x ^ 2 + x - 1) / x ^ 2), 1.7), (:(log(x ^ 2 - 3) / (x - 1) ^ 2), 1.9))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !occursin("li2", string(F))
        @test isapprox(real(ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
    end
end

# step DL with a pair of poles c, c̄ ∈ ℚ(i): Re, Im Li₂(v/|K| e^(-i arg K)); with u = exp(x), Rubi 200
@testset "log(a x + b)·r(x) with complex poles (step DL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    Main.eval(:(const repolylog = $(Risch.repolylog)))
    Main.eval(:(const impolylog = $(Risch.impolylog)))
    Main.eval(:(const li2 = $(Risch.li2)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    fd(F, x0, h = 1e-4) = (-ev(F, x0 + 2h) + 8ev(F, x0 + h) - 8ev(F, x0 - h) + ev(F, x0 - 2h)) / (12h)
    for f in (:(log(1 + x) / (1 + x ^ 2)), :(log(x) / (1 + x ^ 2)), :(log(1 + x) / (x * (1 + x ^ 2))),
              :(log(2x + 1) / (x ^ 2 + 2x + 2)), :(log(3 - x) / (x ^ 2 + 4)), :(log(1 + x) / ((1 + x) * (1 + x ^ 2))),
              :(log(1 + exp(x)) / (1 + exp(2x))), :(log(1 + exp(2x)) / (1 + exp(4x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("polylog(2,", string(F))
        for x0 in (0.31, 0.8, 1.7, 2.9)
            @test isapprox(fd(F, x0), ev(f, x0); rtol = 1e-6, atol = 1e-9)
        end
    end
    # step US: exp(2x) = U² for u = exp(x)
    @test string(Risch.risch_integrate(:(exp(x) / (1 + exp(2x))), :x; build = build, lift = identity)) == "atan(exp(x))"
    SymEngine.@vars x
    F = integrate(log(1 + x) / (1 + x ^ 2), x)
    @test F isa Risch.IntegralWithRootSums && occursin("impolylog(2", string(F))
    # over a parameter field: a, b, c in the log (poles in ℚ(i)), or poles a ± i·k from a quadratic factor; with
    # step AP, atan(x - a)/(x + a) (Rubi 1668)
    evp(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 1.3), :(b = 2.1), :(c = 0.6), :(x = $x0)), e))
    fdp(F, x0, h = 1e-4) = (-evp(F, x0 + 2h) + 8evp(F, x0 + h) - 8evp(F, x0 - h) + evp(F, x0 - 2h)) / (12h)
    for f in (:(log(x + c) / (1 + x ^ 2)), :(log(b * x - a) / (1 + x ^ 2)), :(x * log(x + a) / (1 + x ^ 2)),
              :(log(x) / (1 + (x - a) ^ 2)), :(log(x - a) / (4 + (x - b) ^ 2)), :(atan(x) / (x + c)),
              :(atan(x - a) / (x + a)), :(atan(a + b * x) / (c + x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("polylog(2,", string(F))
        for x0 in (1.9, 2.7, 3.3)
            @test isapprox(fdp(F, x0), evp(f, x0); rtol = 1e-6, atol = 1e-9)
        end
    end
end

# step AP: ∫ A·L by parts, L = asin, log, atan, … of an algebraic argument, A free of L with an elementary
# integral Q: ∫ A L = Q L - ∫ Q L′ (Rubi 230, 234, 235, 236, 240, 1021, 1669, 1673); with step EP's (√R)² = R in
# L′ (Rubi 265)
@testset "A·L by parts, L = asin, log, … (step AP)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for (f, pts) in ((:(log(x + sqrt(1 + x ^ 2)) / (1 - x ^ 2) ^ (3 // 2)), (0.3, 0.7)),
                     (:(asin(x) / (1 + x ^ 2) ^ (3 // 2)), (-0.4, 0.3, 0.7)),
                     (:(log(x + sqrt(x ^ 2 - 1)) / (1 + x ^ 2) ^ (3 // 2)), (1.3, 2.7)),
                     (:(x ^ 3 * (asin(x) / sqrt(1 - x ^ 4))), (0.3, 0.7)), (:(x ^ 3 * asin(x ^ 2)), (-0.5, 0.3, 0.7)),
                     (:(asin(sqrt(1 - x ^ 2)) / sqrt(1 - x ^ 2)), (0.3, 0.7)), (:(asin(tanh(x)) * exp(x)), (0.3, -0.7)),
                     (:(sin(x) * atan(sqrt(sec(x) - 1))), (0.3, 1.2)), (:(acot(x) / x ^ 2), (0.3, 1.2)),
                     (:(asin(x / sqrt(1 - x ^ 2))), (-0.5, 0.3, 0.6)), (:(sqrt(sqrt(1 - x ^ 2) ^ 2 - x ^ 2)), (0.3, 0.6)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox(real(ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# step HS: ∫ c xᵐ (α + β xⁿ)^q with m or q symbolic as a ₂F₁ term (Rubi 350, 1164, 1171, 1183, 1226, 1231, 1371,
# 1508, 1513, 1520)
@testset "xᵐ(α + βxⁿ)^q, symbolic exponents: ₂F₁ (step HS)" begin
    Risch.HYP_ANSWERS[] = true
    try
        build(op, args...) = Expr(:call, nameof(op), args...)
        isdefined(Main, :_₂F₁) || Main.eval(:(const _₂F₁ = $(Risch._₂F₁)))
        subst(ex, d) = ex isa Symbol ? get(d, ex, ex) : ex isa Expr ? Expr(ex.head, (subst(a, d) for a in ex.args)...) : ex
        vals = Dict{Symbol,Any}(:m => 0.37, :a => 1.3, :q => -0.6, :b => 0.7)
        ev(e, x0) = (vals[:x] = x0; Core.eval(Main, subst(e, vals)))
        for f in (:(1 / (x ^ m * (a ^ 3 + x ^ 3))), :(1 / (x ^ m * (a ^ 4 - x ^ 4))), :(x ^ m * (1 + x ^ 2) ^ q),
                  :(x ^ m / (1 + x)), :(3 * x ^ m * (a + b * x ^ 2) ^ (1 // 2)))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            @test occursin("_₂F₁", string(F))
            for x0 in (0.31, 0.57, 0.9)
                @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
            end
        end
        # m = -1 (after u = eˣ, u = a^(m x)): ₂F₁(1, -q; 1 - q; α/(α + βxⁿ)) or, for β/α < 0, ₂F₁(1, q + 1; q + 2; w)
        # (Rubi 1508, 1513, 1520)
        merge!(vals, Dict(:m => 1.37, :n => 0.45, :r => 2.0, :s => 3.0))
        for (f, pts) in ((:((1 + x ^ 2) ^ q / x), (-0.6, 0.31, 0.9)), (:((2 - x ^ 3) ^ q / x), (0.31, 0.9)),
                         (:((1 + a ^ (m * x)) ^ n), (-0.6, 0.31, 0.9)), (:((1 - a ^ (m * x)) ^ n), (-0.6, -0.31)),
                         (:((a + b * exp(n * x)) ^ (r / s)), (-0.6, 0.31, 0.9)))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            @test occursin("_₂F₁(1,", string(F))
            for x0 in pts
                @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
            end
        end
        # (p₀ + p₁x)(A₀ + A₁x + A₂x²)^q by completing the square (Rubi 1226, 1231); sinᵖ cosʳ by u = sin (350, 1371)
        merge!(vals, Dict(:a => 2.3, :b => 0.7, :c => 1.4, :b1 => 1.1, :c1 => 0.8, :p => 0.45, :m => 0.37))
        for (f, pts) in ((:((b1 + c1 * x) * (a + 2 * b * x + c * x ^ 2) ^ n), (-0.6, 0.31, 0.9)),
                         (:((b1 + c1 * x) / (a + 2 * b * x + c * x ^ 2) ^ n), (-0.6, 0.31, 0.9)),
                         (:((2 + 3x) * (1 + x ^ 2) ^ q), (-0.6, 0.31, 0.9)),
                         (:(sin(x) ^ p), (0.31, 1.4, 2.9)), (:(sin(x) ^ (2m) * cos(x) ^ (2m)), (0.31, 0.9, 1.4)),
                         (:(cos(x) ^ p), (0.31, 1.4)), (:(3 * sin(x) ^ p / cos(x) ^ 2), (0.31, 2.0, 2.9)))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            @test occursin("_₂F₁(", string(F))
            for x0 in pts
                @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
            end
        end
        # SymEngine: through the special-function fallback (a ₂F₁ term of symbols is kept as an Expr)
        SymEngine.@vars x m a
        F = integrate(1 / (x ^ m * (a ^ 3 + x ^ 3)), x)
        @test F isa Risch.IntegralWithRootSums && occursin("_₂F₁", string(F))
    finally
        Risch.HYP_ANSWERS[] = false
    end
end

# parameters in quartic radicals by u = x² (x²: also when only x⁴ is a subterm; f/u′ a rational function of x²),
# and step PR for A x² + B x + C with A < 0 at the parameter values even when the radicand has no real values
# there (Rubi 475, 477, 478, 1094); for (n₁u + n₀)/(d₁u + d₀) the sign of κ at the parameter values (1444)
@testset "parameter radicals: u = x², A < 0 (steps US, PR)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    subst(ex, d) = ex isa Symbol ? get(d, ex, ex) : ex isa Expr ? Expr(ex.head, (subst(a, d) for a in ex.args)...) : ex
    vals = Dict{Symbol,Any}(:e => 2.0, :k => 0.5, :alpha => 0.7, :h => 1.5, :epsilon => 0.4, :a => 1.3, :b => 0.3)
    vals_ab = Dict{Symbol,Any}(:a => 0.6, :b => 1.5)                   # a < b, as the parameter convention
    ev(e, v, x0) = (vals[v] = x0; Core.eval(Main, subst(e, vals)))
    for (f, v, pts) in ((:(1 / sqrt(e * r - 1 - k * r ^ 2)), :r, (1.0, 1.6)),
                        (:(r / sqrt(2 * e * r ^ 2 - alpha ^ 2 - 2 * k * r ^ 4)), :r, (1.0, 1.3)),
                        (:(1 / (r * sqrt(2 * h * r ^ 2 - alpha ^ 2 - 2 * k * r ^ 4))), :r, (0.6, 1.3)),
                        (:(1 / (r * sqrt(2 * h * r ^ 2 - alpha ^ 2 - epsilon ^ 2 - 2 * k * r ^ 4))), :r, (0.6, 1.3)),
                        (:(x / sqrt(a ^ 4 - x ^ 4)), :x, (0.3, 1.1)), (:(1 / (r * sqrt(b - r ^ 2))), :r, (0.2, 0.4)),
                        (:(x ^ 3 / (1 + x ^ 8)), :x, (0.3, 1.1)),
                        # (κ u/(u - 1) with κ = a³ - b³ < 0 at a < b: written (-κ) u/(1 - u); Rubi 1444)
                        (:(tan(x) / (a ^ 3 + b ^ 3 * tan(x) ^ 2) ^ (1 // 3)), :x, (0.3, 0.9, -0.5)))
        F = Risch.risch_integrate(f, v; build = build, lift = identity)
        occursin("tan", string(f)) && merge!(vals, vals_ab)
        for x0 in pts
            @test isapprox((ev(F, v, x0 + 1e-6) - ev(F, v, x0 - 1e-6)) / 2e-6, ev(f, v, x0); rtol = 1e-6)
        end
    end
end

# step US with u = asin(x/a): u′ = 1/√(a² - x²) (a > 0), the integrand's radical, cancelled in f/u′ (Rubi 1110)
@testset "u = asin(x/a) (step US)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.7)), e))
    for f in (:(asin(x / a) ^ (3 // 2) / sqrt(a ^ 2 - x ^ 2)), :(asin(x / a) ^ 2 / sqrt(a ^ 2 - x ^ 2)),
              :(acos(x / a) / sqrt(a ^ 2 - x ^ 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.1)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    SymEngine.@vars x a
    # (a √(1 - x²/a²)/√(a² - x²) = a/|a|: asin(x/a)³/3 alone holds for a > 0 only)
    F = integrate(asin(x / a) ^ 2 / sqrt(a ^ 2 - x ^ 2), x)
    @test string(F) == "(1/3)*a*asin(x/a)^3*sqrt(1 - x^2/a^2)/sqrt(a^2 - x^2)"
    for av in (1.7, -1.7), x0 in (0.3, 1.1)
        evs(e, t) = Float64(SymEngine.N(SymEngine.subs(e, x => t, a => av)))
        @test isapprox((evs(F, x0 + 1e-6) - evs(F, x0 - 1e-6)) / 2e-6, evs(asin(x / a) ^ 2 / sqrt(a ^ 2 - x ^ 2), x0); rtol = 1e-6)
    end
end

# step IH: atanh, acoth, asinh, acosh as logarithms
@testset "inverse hyperbolic functions as logarithms (step IH)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.3), :(li2 = $(Risch.li2))), e))
    for (f, pts) in ((:(atanh(x)), (0.1, 0.3, 0.6)), (:(x * atanh(x) ^ 2), (0.1, 0.3, 0.6)), (:(atanh(a * x) / x), (0.1, 0.3, 0.6)),
                     (:(atanh(x) / (1 - x ^ 2)), (0.1, 0.3, 0.6)), (:(asinh(x)), (-0.6, 0.3, 1.6)), (:(asinh(x) ^ 2), (-0.6, 0.3, 1.6)),
                     (:(x ^ 2 * asinh(a * x)), (-0.6, 0.3, 1.6)), (:(acosh(x)), (1.2, 2.0, 3.1)), (:(x * acosh(x)), (1.2, 2.0, 3.1)),
                     (:(acoth(x)), (1.2, 2.0, 3.1)), (:(acoth(x) / x ^ 2), (1.2, 2.0, 3.1)),
                     (:(asech(x)), (0.1, 0.4, 0.9)), (:(x * asech(a * x)), (0.1, 0.4, 0.7)), (:(asech(x) / x ^ 2), (0.1, 0.4, 0.9)),
                     (:(acsch(x)), (-1.6, 0.3, 1.6)), (:(x ^ 2 * acsch(a * x)), (-1.6, 0.3, 1.6)), (:(acsch(x) / x ^ 3), (-1.6, 0.3, 1.6)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox(real(ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # by parts first (step AP): the answer keeps the function
    build2(op, args...) = Expr(:call, nameof(op), args...)
    for (f, L) in ((:(asinh(x)), "asinh(x)"), (:(asech(x)), "asech(x)"), (:(x * acsch(x)), "acsch(x)"))
        @test occursin(L, string(Risch.risch_integrate(f, :x; build = build2, lift = identity)))
    end
    # ∫ asech(a x)/x needs polylogarithms; u′ = 0 in step US's tower was a DivideError
    @test_throws Risch.NotElementary Risch.risch_integrate(:(asech(a * x) / x), :x; build = build, lift = identity)
    # by parts, Q = ∫ x³ log(1 - x²) has log(x² - 1): its iπ (|x| < 1) times atanh x was lost in ∫ Q L′, a wrong
    # answer the numeric check rejected. The tower keeps it: κ = log(x² - 1) - log(1 - x²) is an opaque constant
    # (see `make_log`), and the answer holds inside and outside |x| < 1
    let f = :(x ^ 3 * atanh(x) * log(1 - x ^ 2))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        evc(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0)))), e))
        for x0 in (0.3, -0.5, 1.5, -2.5)
            @test isapprox((evc(F, x0 + 1e-6) - evc(F, x0 - 1e-6)) / 2e-6, evc(f, x0); rtol = 1e-6)
        end
    end
end

# step AL for the inverse hyperbolic functions: y = c x, √(d + d y²) = √d √(1 + y²) (step RK); then step US before
# by parts, and a factor (a + b L) term by term, so the answers keep asinh
@testset "asinh(c x) with parameters (steps AL, IH)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(b = 1.3), :(c = 0.9), :(d = 1.6)), e))
    for (f, G) in ((:((a + b * asinh(c * x)) / sqrt(d + c ^ 2 * d * x ^ 2)), "(a + b * asinh(c * x)) ^ 2"),
                   (:(x * sqrt(d + c ^ 2 * d * x ^ 2) * (a + b * asinh(c * x))), "asinh(c * x)"),
                   (:((x ^ 5 * (a + b * asinh(c * x))) / sqrt(d + c ^ 2 * d * x ^ 2)), "asinh(c * x)"),
                   (:(asinh(x) / sqrt(x ^ 2 + 1)), "1//2 * asinh(x) ^ 2"))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin(G, string(F)) && !occursin("log", string(F))
        for x0 in (-0.6, 0.4, 1.7)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# step AL: asin, acos, acsc, asec of a x + b with parameters: y = a x + b, the radicands rewritten in y (1 - c²x² ↦ 1 - y²);
# step RY declines towers over ℚ(i) (a RischError before)
@testset "asin, acos of a x + b with parameters (step AL)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.3), :(c = 0.6),
                                              :(clausen = $(Risch.clausen)), :(clausen2 = $(Risch.clausen2))), e))
    for (f, pts) in ((:(x ^ 3 * asin(a * x) ^ 3), (0.1, 0.25, 0.4)), (:(asin(a * x) ^ 3 / x ^ 2), (0.1, 0.25, 0.4)),
                     (:(acos(a * x - c) ^ 2), (0.1, 0.25, 0.4)), (:(x ^ 2 * acos(c * x)), (0.1, 0.25, 0.4)),
                     (:(x * asin(c * x) / sqrt(1 - c ^ 2 * x ^ 2)), (0.1, 0.25, 0.4)),
                     (:(asin(a * x) ^ 2 / sqrt(1 - a ^ 2 * x ^ 2)), (0.1, 0.25, 0.4)),
                     (:(asin(a * x) / (1 - a ^ 2 * x ^ 2) ^ (3 // 2)), (0.1, 0.25, 0.4)),
                     (:(asec(a * x) / x), (1.1, 2.0, 3.0)), (:(acsc(a * x) * x), (1.1, 2.0, 3.0)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    F = Risch.risch_integrate(:(x * asin(x) / sqrt(1 - c ^ 2 * (x / c) ^ 2)), :x; build = build, lift = identity)
    @test isapprox((ev(F, 0.3 + 1e-6) - ev(F, 0.3 - 1e-6)) / 2e-6, ev(:(x * asin(x) / sqrt(1 - x ^ 2)), 0.3); rtol = 1e-6)
end

# step LS: a sum term by term, grouped by radicals (Rubi 219, 220); step EP: (bʷ)^r = b^(w r) (Rubi 1533)
@testset "sums term by term (step LS); (bʷ)^r (step EP)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(1 / x + (1 + 1 / x) / (x + log(x)) ^ (3 // 2)),
              :((log(x) ^ 2 + 2 * x * log(x) + x ^ 2 + (x + 1) * sqrt(x + log(x))) / (x * (x + log(x)) ^ 2)),
              :(cos((3x) / 2) / (3 ^ (3x)) ^ (1 // 4)), :(x * sqrt(exp(2x))),
              # step US with θ = log x, exp x linear in u's radicand: θ = U^m - x (Rubi 220)
              :((log(x) ^ 2 + 2 * x * log(x) + x ^ 2 + (x + 1) * sqrt(x + log(x))) / (x * log(x) ^ 2 + 2 * x ^ 2 * log(x) + x ^ 3)),
              :((1 + exp(x)) / (x ^ 2 + 2 * x * exp(x) + exp(2x))), :((1 + exp(x)) / ((x + exp(x)) * (exp(x) + x) ^ (1 // 3))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.7, 1.6)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# step NS: nested radicals, the inner radical rationalized: u = √((p x + q)/(r x + s)) or u = x + √(x² + B x + C)
# (Rubi 192, 467, 1665)
@testset "nested radicals (step NS)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.3)), e))
    for (f, pts) in ((:(sqrt(1 / x + sqrt(1 + 1 / x))), (0.4, 1.3, 2.7)), (:(sqrt(x + sqrt(x ^ 2 + a ^ 2)) / x), (0.4, 2.7)),
                     (:(sqrt(x + sqrt(x ^ 2 + 1)) / x), (0.4, 2.7)), (:(1 / sqrt(x + sqrt(x ^ 2 - 1))), (1.3, 2.7)),
                     (:(sqrt(sqrt(x) + 2) / x), (0.4, 2.7)), (:(asin(sqrt((x - a) / (x + a)))), (1.5, 2.7)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# step CS: nested radicals with coefficients in ℚ(√d), x = σy and the radicands made κ·(over ℚ), √κ ∈ ℚ(√d) or
# √b·d^(1/4) taken out by step IT (Rubi 190)
@testset "nested radicals over ℚ(√d) (step CS)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(sqrt(sqrt(2) + sqrt(x) + sqrt(2 + sqrt(8) * sqrt(x) + 2x))), :(x * sqrt(sqrt(2) + sqrt(x) + sqrt(2 + sqrt(8) * sqrt(x) + 2x))),
              :(sqrt(sqrt(3) + sqrt(x) + sqrt(3 + sqrt(12) * sqrt(x) + 2x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.2, 2.5)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# step PP: √(g + c₁), √(g + c₂): w = √(g + c₁) - √(g + c₂) for g = x, after u = g for g = sec, exp, cosh, … (Rubi 262)
@testset "pairs of square roots √(g + c₁), √(g + c₂) (step PP)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for (f, pts) in ((:(sqrt(sqrt(x + 1) - sqrt(x - 1))), (1.3, 2.1, 4.7)), (:(sqrt(sqrt(x + 3) + sqrt(x - 1))), (1.3, 2.1, 4.7)),
                     (:(x / sqrt(sqrt(x + 2) - sqrt(x))), (1.3, 2.1, 4.7)),
                     (:(sqrt(sqrt(sec(x) + 1) - sqrt(sec(x) - 1))), (0.3, 0.8, 1.3)),
                     (:(sqrt(sqrt(sec(2x) + 1) + sqrt(sec(2x) - 1))), (0.1, 0.3, 0.7)),
                     (:(sqrt(sqrt(exp(x) + 1) - sqrt(exp(x) - 1))), (0.3, 0.8, 1.3)),
                     (:(sqrt(sqrt(cosh(x) + 1) - sqrt(cosh(x) - 1))), (0.1, 0.3, 0.7)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !occursin("RootSum", string(F))
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # where h′ is the negative of h′ written in u (tan x < 0 for sec, sin x < 0 for cos): the factor σ = ±1
    for f in (:(sqrt(sqrt(sec(x) + 1) - sqrt(sec(x) - 1))), :(1 / (sec(x) ^ (3 / 2) * sqrt(1 + sec(x)))),
              :(1 / (sqrt(cos(x)) * sqrt(1 + cos(x)))), :(sqrt(1 + cos(3x + 1)) / sqrt(cos(3x + 1))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (-0.4, -0.1, 0.1, 6.0)
            ev(f, x0) isa Real || continue
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# step MR, then step SQ for a rational radicand with square factors: s = sin x, √(s²(2 - s²))/(1 - s²) (Rubi 260);
# s = tan x, √(2s²/(1 - s²)) (Rubi 1448); a RootSum in s put back (`subst_answer`, Rubi 229)
@testset "trigonometric radicands (steps MR, SQ)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for (f, pts) in ((:(sec(x) / sqrt(sec(x) ^ 4 - 1)), (0.4, 1.2, 2.0)),
                     (:((2 * tan(x) ^ 2 - cos(2x)) / (cos(x) ^ 2 * (tan(x) * tan(2x)) ^ (3 // 2))), (0.3, 0.6)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # Rubi 229, on both sides of π/2: a quadratic radicand in tan x, now in closed form by step TQR (it was a RootSum
    # in s = tan x, put back by `subst_answer`)
    f = :(sqrt(tan(x) ^ 2 + 2 * tan(x) + 2))
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test !(F isa Risch.IntegralWithRootSums)
    for x0 in (0.31, -0.4, 1.2, 2.0)
        @test isapprox((ev(F, x0 + 1e-5) - ev(F, x0 - 1e-5)) / 2e-5, ev(f, x0); rtol = 1e-6)
    end
end

# step AT: atan(u) by the substitution u = tan t, then step CL (Rubi 1653, 1655, 1656, 1659)
@testset "atan(u) by u = tan t (step AT)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(x ^ 3 * atan(x) / (1 + x ^ 2)), :(x ^ 3 * atan(x) / (1 + x ^ 2) ^ 2), :(x ^ 5 * atan(x) / (1 + x ^ 2) ^ 2),
              :(atan(x) * (1 + x ^ 2) ^ 2 / x ^ 5), :(atan(2x + 1) / (2x + 1)))   # (atan(x)/x: step LP, Ti₂)
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("clausen2", string(F))
        for x0 in (0.3, 1.1, 2.0, -0.7, -4.0, 9.0)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # a term type without clausen2: the special-function fallback through Expr (steps CL and AT)
    SymEngine.@vars x
    for f in (x * tan(x), x * atan(x) / (1 + x ^ 2))
        F = integrate(f, x)
        @test F isa Risch.IntegralWithRootSums && occursin("clausen2", string(F))
    end
end

# asec, acsc: √(1 - 1/u²) is kept (√(u² - 1)/u held for u > 1 only); check both signs
@testset "asec, acsc for u < -1" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for g in (:(asec(x)), :(acsc(x)), :(x * asec(x)), :(asec(2x + 1)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        for x0 in (-3.5, -2.0, 2.0, 3.0)
            @test isapprox(real((ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6), ev(g, x0); rtol = 1e-5)
        end
    end
end

# Expr terms. Giac.jl writes log as `ln`: the operation name ln is read as log (shown here with
# Expr terms); an Expr has the call 1 // 3 for a rational number; an Expr answer of an inner
# integration (u-substitution) has Symbol operations such as :expinti
@testset "Expr terms" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ∫(f, x) = Risch.risch_integrate(f, x; build = build, lift = identity)
    @test ∫(:(x ^ (1 // 3)), :x) isa Expr
    @test ∫(:(1 / (1 + x ^ 2) ^ (3 // 2)), :x) isa Expr
    @test occursin("expinti", string(∫(:((t * exp(t ^ 2)) / (1 + t ^ 2)), :t)))
    for (f, g) in ((:(ln(x)^2), :(log(x)^2)), (:(1 / (x * ln(x))), :(1 / (x * log(x)))), (:(x * ln(x)), :(x * log(x))))
        @test ∫(f, :x) == ∫(g, :x)
    end
end

# one radical of an exponential/logarithmic tower element: ∫ A yʳ = B yʳ by the Risch differential equation
# (step RY; Rubi 218)
@testset "radicals of tower elements (step RY)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:((3 * (x + ℯ ^ x) ^ (1 // 3) + (2 * x ^ 2 + 3x) * ℯ ^ x + 5 * x ^ 2) / (x * (x + ℯ ^ x) ^ (1 // 3))),
              :((3x + 2 * log(x) + 1) / (2 * sqrt(x + log(x)))),
              :(exp(x) * (2 + (3x + 1) * exp(x)) / (2 * sqrt(1 + x * exp(x)))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !occursin("exp(log", string(F))   # (step LU's x = eᵘ: eᵘ back as x, not exp(log(x)))
        for x0 in (0.7, 1.9)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # a denominator x + y rationalized and a logarithmic part log((x + y)/(x - y)), y = √(x + log x) (SymPy #4231,
    # Wikipedia's Risch example; answer 2(y + log(x + y))), also with the quotient as SymJ writes it, (x + y)⁻¹. The
    # rest of the answer, log(x - x² + log x), is a logarithm of a negative number: complex values
    evc(e, x0) = Core.eval(Main, Expr(:let, :(x = $(complex(x0))), e))
    y = :(sqrt(x + log(x)))
    for f in (:((1 + 2x + $y * (1 + 3x) + x ^ 2) / (x * (x + $y) * $y)),
              :((1 + 2x + $y * (1 + 3x) + x ^ 2) * x ^ -1 * (x + $y) ^ -1 * $y ^ -1))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("log((x + sqrt(x + log(x)))", string(F))
        for x0 in (0.7, 1.9, 4.5)
            @test isapprox((evc(F, x0 + 1e-6) - evc(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# a square root of a negative constant (I written as √-1) is an opaque constant, as √(2h) is: the answer is an
# identity in it (Rubi 492)
@testset "square roots of negative constants as opaque constants" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    vals = Dict{Symbol,Any}(:a => 0.5 + 0im, :epsilon => 1.5 + 0im)
    subst(e) = e isa Symbol ? get(vals, e, e) :
        (e isa Expr && e.args[1] === :sqrt && e.args[2] isa Real && e.args[2] < 0) ? sqrt(complex(e.args[2])) :
        e isa Expr ? Expr(e.head, map(subst, e.args)...) : e
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $(complex(x0))), subst(e)))
    for f in (:((sqrt(-1) * epsilon * sinh(x) - 1) / ((epsilon * sqrt(-1) * cosh(x) + sqrt(-1) * a) - x)),
              :(1 / (x + sqrt(-1))), :(sqrt(-2) / (x ^ 2 + 1)), :(sqrt(-1) * sin(x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.7, 1.9)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# square roots of a radicand u ≤ 0 on ℝ: u^(p/2) = i^p (-u)^(p/2), i = √-1 opaque (step NP; Rubi 1427, 1437, 1438)
@testset "square roots of never-positive radicands (step NP)" begin
    build(op, args...) = Expr(:call, nameof(op), args...)
    nz(z) = iszero(imag(z)) ? complex(real(z), 0.0) : z      # radicands on the principal branch (+0.0 imaginary part)
    rat(e) = e isa Rational || (e isa Expr && e.args[1] === ://)
    subst(e) = !(e isa Expr) ? e :
        (e.args[1] === :sqrt && e.args[2] isa Real && e.args[2] < 0) ? sqrt(complex(e.args[2])) :
        (e.args[1] === :sqrt || (e.args[1] === :^ && rat(e.args[3]))) ? Expr(:call, e.args[1], :($nz($(subst(e.args[2])))), e.args[3:end]...) :
        Expr(e.head, map(subst, e.args)...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $(complex(x0))), subst(e)))
    for f in (:((-(cos(x) ^ 2) - 5 * sin(x) ^ 2) ^ (3 // 2) * cos(x)), :((4 - 5 * sec(x) ^ 2) ^ (3 // 2)),
              :(1 / (4 - 5 * sec(x) ^ 2) ^ (3 // 2)), :((-1 - 4 * x ^ 2) ^ (3 // 2)), :(1 / sqrt(-1 - x ^ 2)),
              :(x / sqrt(-(x - 1) ^ 2 * (x ^ 2 + 1))), :(1 / ((x + 2) * sqrt(-x ^ 2 - 1))), :(sqrt(x) * sqrt(-x - 1)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.9)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# SymPy #30412, #30413: an operation without a function of that name (loggamma, digamma, polygamma, lambertw from
# SpecialFunctions' names) is a Symbol for the internal Expr builder; merge_exp_powers no longer rebuilds unchanged
# terms (SymEngine has no operation for lambertw(x)). These are refused, not a MethodError
@testset "special-function names refused cleanly" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for f in (:(loggamma(x)), :(digamma(x)), :(polygamma(1, x)), :(cosint(x) * besselj(0, 2 * sqrt(7x))), :(lambertw(x ^ 2)))
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x; build = build, lift = identity)
    end
    x = SymEngine.symbols("x")
    for s in ("loggamma(x)", "digamma(x)", "polygamma(1, x)", "lambertw(x^2)")
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(SymEngine.Basic(s), x)
    end
end

# step LW: x = (w eʷ - b)/a for W(a x + b), then eʷ = (a x + b)/W; ∫ W(x) = x (W - 1 + 1/W). W by Newton
@testset "Lambert W (step LW)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    function W(y)
        w = log1p(y)
        for _ in 1:60
            w -= (w * exp(w) - y) / (exp(w) * (1 + w))
        end
        w
    end
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(c = 1.3), :(lambertw = $W)), e))
    for f in (:(lambertw(x)), :(x * lambertw(x)), :(lambertw(x) / x), :(lambertw(x) ^ 2), :(1 / (1 + lambertw(x))),
              :(sin(lambertw(x))), :(lambertw(c * x)), :(x * lambertw(c * x + 3)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.7, 5.0)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    @test string(Risch.risch_integrate(:(lambertw(x)), :x; build = build, lift = identity)) ==
          "(1 + -1 * lambertw(x) + lambertw(x) ^ 2) * (x / lambertw(x))"
    # SymEngine (lambertw without an operation there)
    x = SymEngine.symbols("x")
    @test occursin("lambertw", string(Risch.risch_integrate(SymEngine.Basic("lambertw(x)"), x)))
end

# SymPy #29882: sinᵖ cosʳ with a fractional exponent, not elementary (an elliptic integral after step HT, or a
# radical refused beside a symbolic exponent): the ₂F₁ of step HS, u = sin x. ₂F₁ by its series (|z| < 1)
@testset "fractional powers of sin and cos (step HS)" begin
    Risch.HYP_ANSWERS[] = true
    try
        build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
        F21(a, b, c, z) = sum(prod((a + j) * (b + j) / ((c + j) * (1 + j)) for j in 0:k-1; init = 1.0) * z^k for k in 0:6000)
        ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(m = 1.7), :(_₂F₁ = $F21)), e))
        for f in (:(sin(x) ^ $(7 // 2) * cos(x) ^ $(3 // 2)), :(sin(x) ^ $(3 // 2)), :(sin(x) ^ $(7 // 2) * cos(x) ^ m),
                  :(sin(x) ^ $(5 // 2) * cos(x) ^ 2))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            for x0 in (0.3, 0.9, 1.3)
                @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
            end
        end
        x = SymEngine.symbols("x")
        @test occursin("₂F₁", string(Risch.risch_integrate(sin(x) ^ (3 // 2), x)))
    finally
        Risch.HYP_ANSWERS[] = false
    end
end

# SymPy #29909: A(x) erf(ax + b) by parts with Q = ∫ A, then ∫ Q e^(∓u²) with Q's exponentials merged
# (eˣ e^(-x²) as e^(x - x²), whose erf term step SF finds)
@testset "erf and erfi times a factor (by parts)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(erf = $(SpecialFunctions.erf)),
                                                :(erfi = $(SpecialFunctions.erfi))), e))
    for f in (:(exp(x) * erf(x)), :(x * exp(x) * erf(x)), :(x * erf(x)), :(exp(-x) * erfi(x)), :(x * exp(x) * erfi(2x)),
              :(exp(a * x) * erf(x)), :(exp(2x) * erf(x) + x))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (-0.7, 0.4, 1.3)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
    # (∫ 1/x = log x is not rational: not elementary, step SN)
    @test_throws Risch.NotElementary Risch.risch_integrate(:(erf(x) / x), :x; build = build, lift = identity)
    # Q = ∫ A a multiple of erf(u) itself: ∫ erf(x) e^(-x²) = √π erf(x)²/4 (SymPy #27586; a stack overflow, then)
    F = Risch.risch_integrate(:(erf(x) * exp(-x ^ 2)), :x; build = build, lift = identity)
    for x0 in (-0.7, 0.4, 1.3)
        @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, SpecialFunctions.erf(x0) * exp(-x0^2); rtol = 1e-5)
    end
end

# SymPy #27586: a term type whose exp(u) is the power ℯ^u (SymEngine; SymJ, arguments [ℯ, u]) had its exponent
# read as ℯ in the erf-by-parts route (exp(x + ℯ) in the answer of ∫ eˣ erf x), and the assembled answer was not
# checked. Exponents are read through `exp_arg`, and the answer is checked numerically
@testset "SymEngine: erf by parts with exp(u) as ℯ^u" begin
    SymEngine.@vars x
    for f in (exp(x) * SpecialFunctions.erf(x), exp(-x) * SpecialFunctions.erf(x), x * exp(x) * SpecialFunctions.erf(x),
              SpecialFunctions.erf(x) * exp(-x^2), x * SpecialFunctions.erf(x), (x + 1) * SpecialFunctions.erf(x))
        F = Risch.risch_integrate(f, x)
        @test !(F isa Risch.IntegralWithRootSums)
        @test !occursin("exp(1)", string(F))
        for x0 in (-0.7, 0.4, 1.3)
            @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(F, x) - f, x => x0))) < 1e-10
        end
    end
end

# SymPy #27374: radicals of transcendental constants (√π) are opaque constants, and step IT takes x-free factors
# with π out (beside √2, which fixes the constant field, π could not be a new constant). The integrand is a
# polynomial in z with √π, e^(R²a²/2) and erf(a√(R²)/√2) in its coefficients
@testset "radicals of π are constants (SymPy #27374)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, z0) = Core.eval(Main, Expr(:let, Expr(:block, :(z = $z0), :(a = 0.7), :(R = 1.3), :(erf = $(SpecialFunctions.erf))), e))
    E = :(exp(R ^ 2 * a ^ 2 / 2))
    Ec = :(-sqrt(2) * a ^ 3 * z ^ 2 / (R ^ 2 * sqrt(π) * $E) - 3 * sqrt(2) * a * z ^ 2 / (R ^ 4 * sqrt(π) * $E) +
           sqrt(2) * a / (R ^ 2 * sqrt(π) * $E) + 3 * erf(sqrt(2) * sqrt(R ^ 2) * a / 2) * z ^ 2 / (R ^ 2) ^ (5 // 2) -
           erf(sqrt(2) * sqrt(R ^ 2) * a / 2) / (R ^ 2) ^ (3 // 2))
    for f in (:(sqrt(2) / sqrt(π)), :(sqrt(2) * z / sqrt(π)), :(sqrt(π) * z ^ 2), Ec)
        F = Risch.risch_integrate(f, :z; build = build, lift = identity)
        for z0 in (-0.9, 0.4, 1.1)
            @test isapprox((ev(F, z0 + 1e-6) - ev(F, z0 - 1e-6)) / 2e-6, ev(f, z0); rtol = 1e-6, atol = 1e-9)
        end
    end
    # ∫_{-R}^{R} Ec dz = -2√2 R a³ e^(-R²a²/2)/(3√π)
    F = Risch.risch_integrate(Ec, :z; build = build, lift = identity)
    @test ev(F, 1.3) - ev(F, -1.3) ≈ -2 * sqrt(2) * 1.3 * 0.7^3 * exp(-1.3^2 * 0.7^2 / 2) / (3 * sqrt(π))
end

# SymPy #26922: e^(A x² + B x + C) with A a parameter expression: √π/(2√(-A)) e^E erf(√(-A)(x + h)), erf or erfi by
# the sign of A (the oracle, else the parameters' positive values: erf for -a). An antiderivative for either sign
# of a (checked at a < 0 too, in complex arithmetic: erf(i y) = i erfi(y))
@testset "erf with parameter coefficients (SymPy #26922)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, av) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = $(complex(av))), :(b = $(complex(1.3))),
                                                    :(erf = $(SpecialFunctions.erf)), :(erfi = $(SpecialFunctions.erfi))), e))
    for (f, fn) in ((:(exp(-a * x ^ 2 + b * x)), "erf"), (:(exp(-a * x ^ 2)), "erf"), (:(x * exp(-a * x ^ 2 + sqrt(b) * x)), "erf"),
                    (:(x ^ 2 * exp(-a * x ^ 2)), "erf"), (:(exp(a * x ^ 2)), "erfi"))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin(fn * "(", string(F))
        for av in (0.8, -0.6), x0 in (-0.7, 0.4, 1.3)
            @test isapprox((ev(F, x0 + 1e-6, av) - ev(F, x0 - 1e-6, av)) / 2e-6, ev(f, x0, av); rtol = 1e-6)
        end
    end
end

# SymPy #30167, step XP: P(x) R(eˣ) by parts with Q = ∫ R, then ∫ P′ Q (log(1 + c eᵏˣ): Li₂). x²/(eˣ - 1) needs Li₃ (step PX)
@testset "polynomial times a rational function of exp (step XP)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(li2 = z -> $(PolyLog.li2)(complex(z)))), e))
    for f in (:(x / (exp(x) - 1)), :(x / (exp(x) + 1)), :((2x + 1) / (exp(x) - 1)), :(x / (exp(2x) + 3)), :(x * exp(x) / (exp(x) + 1)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("li2", string(F))
        for x0 in (0.4, 1.3, 2.2)
            @test isapprox(real((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6), real(ev(f, x0)); rtol = 1e-5)
        end
    end
    # x²/(eˣ - 1): Li₂, Li₃ by step PX (complex form, as Rubi writes it: x²log(1 - eˣ) + 2x Li₂(eˣ) - 2Li₃(eˣ) - x³/3).
    # For x > 0, eˣ is on the cut of log(1 - z) and Li_n(z): evaluated with every zero imaginary part +0 (as the
    # mixed-sign checker does), log and Li_n take the same side (in plain complex arithmetic 1 - eˣ has -0im)
    F = Risch.risch_integrate(:(x ^ 2 / (exp(x) - 1)), :x; build = build, lift = identity)
    @test occursin("polylog(3,", string(F))
    function ev3(e, x0)
        go(t) = begin
            z = t === :x ? complex(x0) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? (t.args[1] === :polylog ? Risch.polylog : Core.eval(Main, t.args[1]))(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
            w = ComplexF64(z)
            iszero(imag(w)) ? complex(real(w), 0.0) : w
        end
        go(e)
    end
    for x0 in (0.4, 1.3, 2.2)
        @test isapprox((ev3(F, x0 + 1e-6) - ev3(F, x0 - 1e-6)) / 2e-6, x0 ^ 2 / (exp(x0) - 1); rtol = 1e-5)
    end
end

# SymPy #30756: a power with base 0 is refused with log 0 undefined, not "the negative constant 0"
@testset "power with base 0: the refusal's message" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    err = try Risch.risch_integrate(:(0 ^ (x - 1)), :x; build = build, lift = identity) catch e; e end
    @test err isa Risch.RischNotImplemented && occursin("constant 0 is undefined", err.msg) && !occursin("negative", err.msg)
end

# a part of an IntegralWithRootSums with a leading minus is printed after " - " (∫ x/sin x, SymEngine)
@testset "IntegralWithRootSums printing: minus signs" begin
    x = SymEngine.symbols("x")
    s = string(Risch.risch_integrate(x / sin(x), x))
    @test occursin("- clausen2", s) && !occursin("+ -1 * clausen2", s)
end

# SymPy #26508, step CI: the imaginary unit is i of ℚ(i), not a parameter (as one, 1/(1 + i tan x)² gave RootSum coefficients
# with the denominator (1 + i²)⁴ = 0). A non-real integrand is integrated as u + i v, u and v real
@testset "integrands with the imaginary unit (SymPy #26508)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $(complex(x0))), e))
    for f in (:(im * x), :(1 / (x + im)), :(1 / tan(x) ^ (3 / 2) / (1 + im * tan(x)) ^ 2), :(exp(im * x)), :(x * exp(im * x)),
              :(1 / (1 + im * sin(x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("im", string(F))
        for x0 in (0.3, 0.7, 1.1)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    x = SymEngine.symbols(:x)
    f = 1 / tan(x) ^ (SymEngine.Basic(3) / 2) / (1 + SymEngine.IM * tan(x)) ^ 2
    F = Risch.risch_integrate(f, x)
    @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(F, x) - f, x => 0.7))) < 1e-10
    # RootSums: those of ∫ v times i (F(a) is then complex); with parameters A, B, a as for a + a tan x
    F = Risch.risch_integrate(:(im / (x ^ 5 + x + 1)), :x; build = build, lift = identity)
    @test F isa Risch.IntegralWithRootSums
    for x0 in (0.3, 1.1)
        @test isapprox((F(x0 + 1e-6) - F(x0 - 1e-6)) / 2e-6, im / (x0 ^ 5 + x0 + 1); rtol = 1e-6)
    end
    F = Risch.risch_integrate(:((A + B * tan(d * x + c)) / tan(d * x + c) ^ (3 / 2) / (a + im * a * tan(d * x + c)) ^ 2), :x;
                              build = build, lift = identity)
    # (the quartic u⁴ + 1 of u = √tan over ℚ(A, B, a) in real form, step BQP: no RootSums)
    @test !(F isa Risch.IntegralWithRootSums) && occursin("im", string(F))
    evp(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(A = 0.6), :(B = -1.7), :(c = 0.2),
                                                  :(d = 0.9)), e))
    for x0 in (0.3, 1.2, 3.6)
        @test isapprox((evp(F, x0 + 1e-6) - evp(F, x0 - 1e-6)) / 2e-6,
                       evp(:((A + B * tan(d * x + c)) / tan(d * x + c) ^ (3 / 2) / (a + im * a * tan(d * x + c)) ^ 2), x0);
                       rtol = 1e-6)
    end
end

# SymPy #26509: x² atan(c + (1 + ic) tan(bx + a)) ran for minutes in the substitutions (steps US and TS2, over
# ℚ(i)(a, b, c, cos a, sin a)), each refused: atan of a non-real argument has no real form. Then refused after step AP alone
# (in a few seconds: step SL takes y = bx + a inside atan); now answered by step AP in complex form (step PX). Step CL writes real parts: not for x/(1 + (2 + (1 + 2i) tan x)²)
@testset "atan of a complex function of tan (SymPy #26509)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    # (now by parts, step AP, with step PX's polylogarithms in complex form; F′ = f with zero imaginary parts as +0)
    function evc(e, vals)
        go(t) = begin
            z = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? (t.args[1] === :polylog ? Risch.polylog : Core.eval(Main, t.args[1]))(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
            w = ComplexF64(z)
            iszero(imag(w)) ? complex(real(w), 0.0) : w
        end
        go(e)
    end
    for g in (:(x ^ 2 * atan(c + (1 + im * c) * tan(b * x + a))), :(x * atan(2 + (1 + 2im) * tan(x))))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 120
        vals = Dict(:a => 0.4, :b => 1.3, :c => 0.7)
        for x0 in (0.3, 1.1, -0.4)
            d = (evc(F, merge(vals, Dict(:x => x0 + 1e-6))) - evc(F, merge(vals, Dict(:x => x0 - 1e-6)))) / 2e-6
            v = evc(g, merge(vals, Dict(:x => x0)))
            @test abs(d - v) <= 1e-6 * max(1, abs(v))
        end
    end
    @test Risch.try_x_trig(:(x * sec(x) ^ 2 / (1 + (2 + (1 + 2im) * tan(x)) ^ 2)), :x; build = build, lift = identity) === nothing
    # a real one is unchanged: ∫ atan(2 tan x) (Rubi 206, by parts)
    F = Risch.risch_integrate(:(atan(2 * tan(x))), :x; build = build, lift = identity)
    @test occursin("atan", string(F))
end

# SymPy #26502, step SQ: square roots of constants with different squarefree parts (√6, √3, √2) as opaque constants,
# the answer checked numerically (a relation s₆ = s₂s₃ or s₂² = 2 the field does not know could hide a zero)
@testset "square roots of constants with different squarefree parts (SymPy #26502)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    f = :((-36 - 2 * sqrt(6) * x ^ 2) / (9 * sqrt(3) + 3 * sqrt(2) * x ^ 2 - x ^ 4))   # x² = (3√2 ± √(18 + 36√3))/2
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test F isa Risch.IntegralWithRootSums
    for x0 in (0.3, 1.1, 2.0)
        @test isapprox((F(x0 + 1e-6) - F(x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
    end
    f = :(1 / (x ^ 2 + sqrt(2)) + 1 / (x ^ 2 + sqrt(3)))
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test occursin("atan", string(F))
    for x0 in (0.3, 1.1, 2.0)
        @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
    end
    x = SymEngine.symbols(:x)
    s(n) = sqrt(SymEngine.Basic(n))
    f = (-36 - 2 * s(6) * x ^ 2) / (9 * s(3) + 3 * s(2) * x ^ 2 - x ^ 4)
    F = Risch.risch_integrate(f, x)
    @test F isa Risch.IntegralWithRootSums
    @test isapprox((F(1.1 + 1e-6) - F(1.1 - 1e-6)) / 2e-6, SymEngine.N(SymEngine.subs(f, x => 1.1)); rtol = 1e-6)
end

# SymPy #24952: √5 beside π, which the field ℚ(i)(√5) of step 10e has no room for: √5 opaque (step SQ)
@testset "a constant square root beside a transcendental constant (SymPy #24952)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, v, x0) = Core.eval(Main, Expr(:let, Expr(:(=), v, x0), e))
    for f in (:(exp(-sqrt(5) * s) * cos(2 * pi * s)), :(exp(-sqrt(5) * s) * sin(pi * s)), :(sqrt(2) * exp(pi * s) * s))
        F = Risch.risch_integrate(f, :s; build = build, lift = identity)
        for s0 in (0.3, 1.1, -0.7)
            @test isapprox((ev(F, :s, s0 + 1e-6) - ev(F, :s, s0 - 1e-6)) / 2e-6, ev(f, :s, s0); rtol = 1e-6)
        end
    end
    s = SymEngine.symbols(:s)
    f = exp(-sqrt(SymEngine.Basic(5)) * s) * cos(2 * SymEngine.PI * s)
    F = Risch.risch_integrate(f, s)
    d = SymEngine.diff(F, s) - f
    @test abs(SymEngine.N(SymEngine.subs(d, s => 0.7))) < 1e-10
end

# SymPy #23949: exp of a constant the constant field has no generator for (exp(e⁵)) as an opaque constant
@testset "exp of a transcendental constant (SymPy #23949)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    f = :(((-x * exp(exp(5)) * log(x) + (x ^ 2 + 13x + 42) * exp(exp(5))) * exp(log(x) / (6 + x)) +
           ((-2x ^ 4 - 24x ^ 3 - 73x ^ 2 - 12x - 36) * exp(x ^ 2) + (-x ^ 2 - 12x - 36) * exp(2)) * exp(exp(5))) / (x ^ 2 + 12x + 36))
    for g in (f, :(exp(exp(5)) * x * exp(x)), :(exp(pi * sqrt(2)) / (1 + x ^ 2)), :(x * exp(exp(1 // 3))))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        for x0 in (0.3, 1.1, 2.0)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(g, x0); rtol = 1e-6)
        end
    end
    @test occursin("exp(exp(5))", string(Risch.risch_integrate(f, :x; build = build, lift = identity)))
end

# SymPy #25314: a radicand with the imaginary unit, i as a parameter (step IP), checked over ℂ
@testset "radicands with the imaginary unit (SymPy #25314)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:(1 / (2 * (1 + x) ^ 2 * sqrt(x ^ 2 - im))), :(1 / sqrt(x ^ 2 - im)), :(x / sqrt(x ^ 2 + 2im)),
              :(sqrt(x ^ 2 - im)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.1, 2.0, -0.6, -2.3)
            fv = ev(f, complex(x0))
            @test isapprox((ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, fv; rtol = 1e-6)
        end
    end
    x = SymEngine.symbols(:x)
    f = 1 / sqrt(x ^ 2 - SymEngine.IM)
    F = Risch.risch_integrate(f, x)
    d = SymEngine.diff(F, x) - f
    @test abs(SymEngine.N(SymEngine.subs(d, x => 0.7))) < 1e-10
end

# SymPy #24025: acos and atan of tower elements, by parts over the sum (step AM); the radicals of the last integrand
# cancel only numerically as written
@testset "inverse trigonometric functions of tower elements (SymPy #24025)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, v, x0) = Core.eval(Main, Expr(:let, Expr(:(=), v, x0), e))
    f = :(t * exp(2t) * log(t) / (t ^ 2 * exp(2t) + 1) + (t ^ 2 * exp(t) * log(t) / (t ^ 2 * exp(2t) + 1) +
          t * log(t) * atan(t * exp(t)) + sqrt(t * exp(t) * log(t)) * exp(-t) * acos(exp(t) * log(t)) / 2 -
          sqrt(t * exp(t) * log(t)) * log(t) / sqrt(-exp(2t) * log(t) ^ 2 + 1)) * exp(t) + exp(t) * log(t) * atan(t * exp(t)) +
          sqrt(t * exp(t) * log(t)) * acos(exp(t) * log(t)) / (2t) + (t * exp(t) * atan(t * exp(t)) +
          sqrt(t * exp(t) * log(t)) * acos(exp(t) * log(t)) / (2 * log(t)) - sqrt(t * exp(t) * log(t)) * exp(t) /
          sqrt(-exp(2t) * log(t) ^ 2 + 1)) / t)
    F = Risch.risch_integrate(f, :t; build = build, lift = identity)
    @test occursin("acos(exp(t) * log(t))", string(F)) && occursin("atan(t * exp(t))", string(F))
    for t0 in (1.05, 1.15, 1.25)                         # (eᵗ log t < 1 for 1 < t < 1.31)
        @test isapprox((ev(F, :t, t0 + 1e-6) - ev(F, :t, t0 - 1e-6)) / 2e-6, ev(f, :t, t0); rtol = 1e-6)
    end
    for (g, pts) in ((:(acos(exp(x)) - x * exp(x) / sqrt(1 - exp(2x))), (-0.9, -0.3)), (:(asin(log(x)) / x), (0.7, 1.5)))
        G = Risch.risch_integrate(g, :x; build = build, lift = identity)
        for x0 in pts
            @test isapprox((ev(G, :x, x0 + 1e-6) - ev(G, :x, x0 - 1e-6)) / 2e-6, ev(g, :x, x0); rtol = 1e-6)
        end
    end
    @test string(Risch.risch_integrate(:(acos(exp(x)) - x * exp(x) / sqrt(1 - exp(2x))), :x; build = build, lift = identity)) ==
          "x * acos(exp(x))"
end

# SymPy #23688: a constant √d (step 10e's ℚ(i)(√d)) and a log part with residues of degree > 2 there: f = g + √d h,
# g and h integrated over ℚ(i) (step CB)
@testset "residues of degree > 2 beside a constant √d (SymPy #23688)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(w = $x0)), e))
    for f in (:(2 * sqrt(3) / ((w - 1 / w) ^ 2 + 1)), :(sqrt(3) * w ^ 2 / (w ^ 4 - w ^ 2 + 1)), :(sqrt(2) / (w ^ 3 + 2)),
              :((1 + sqrt(3) * w) / (w ^ 4 - w ^ 2 + 1)))
        F = Risch.risch_integrate(f, :w; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (0.3, -0.9, 2.5)                          # (w > -2^(1/3): step BN's log(1 + w/2^(1/3)))
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # SymPy #23610: a leaf that is not a term but mentions the variable (an inner definite integral's cases) is refused
    # with the leaf as the exception's term
    leaf = "cases([a > 0] => w, [a < 0] => 2w)"
    err = try
        Risch.risch_integrate(Expr(:call, :*, leaf, :w), :w; build = build, lift = identity)
    catch e
        e
    end
    @test err isa Risch.RischNotImplemented && err.term === leaf && occursin("String", err.msg)
    w = SymEngine.symbols("w")
    g = 2 * sqrt(SymEngine.Basic(3)) / ((w - 1 / w) ^ 2 + 1)
    F = Risch.risch_integrate(g, w)
    for x0 in (0.3, -1.7)
        @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(F, w) - g, w => x0))) < 1e-10
    end
end

# SymPy #24518: |c| of a term free of x is an opaque constant (a definite integral's degenerate cases give |ζ ω|)
@testset "abs of a constant term (SymPy #24518)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = -0.7), :(c = 1.3)), e))
    for f in (:(exp(-abs(a) * x) * sin(x)), :(sin(x) * exp(-abs(a * c) * x) * sin(abs(c) * x)), :(x / (x ^ 2 + abs(a))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 1.1, -0.8)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:(abs(x) * x), :x; build = build, lift = identity)
end

# SymPy #24518 (degenerate cases, ω₁ = Ω): a trigonometric argument c·(v + e) with a parameter shift e is distributed
# to c v + c e (step TD), else exp(i a (t - τ)) brought the constant exp(i a t) to the constant field
@testset "products of sin, cos with a factored shifted argument (SymPy #24518)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(τ = $x0), :(a = 1.3), :(b = 0.7), :(t = 0.4)), e))
    for f in (:(sin(a * τ) * sin(a * (t - τ))), :(sin(a * τ) * cos(a * (t - τ))), :(cos(a * τ) * cos(a * (t - τ))),
              :(sin(a * τ) ^ 2 * cos(a * (t - τ))), :(sin(a * τ) * sin(b * (t - τ))), :(exp(a * τ) * sin(a * (t - τ))))
        F = Risch.risch_integrate(f, :τ; build = build, lift = identity)
        for x0 in (0.3, 1.1, -0.8)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    a, t, τ = SymEngine.symbols("a t τ")
    g = sin(a * τ) * sin(a * (t - τ))
    F = Risch.risch_integrate(g, τ)
    for x0 in (0.3, 1.9)
        @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(F, τ) - g, τ => x0, a => 1.3, t => 0.4))) < 1e-10
    end
end

# stratified scan of 2026-11-05: radicals of a + i a tan(c + d x) reached a step's real-form output (RischError); now
# a refusal (sample 1810), or an answer: sample 1862 through step PQ, sample 2715 (asinh(d x² - i)) in the testset
# "i beside asinh(d x² - i) and csch"
@testset "radicals with i in a step for real integrands: a refusal (scan 2026-11-05)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    imsub(e) = e in (:(sqrt(-1)), :I) ? im : e isa Expr ? Expr(e.head, map(imsub, e.args)...) : e
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 1.13 + 0im), :(A = 0.6 + 0im), :(B = 1.7 + 0im), :(c = 0.4 + 0im),
                                                :(d = 0.9 + 0im), :(x = $t + 0im)), imsub(e)))
    f = :(sqrt(a + I * a * tan(c + d * x)) * tan(c + d * x) ^ (3 // 2) * (A + B * tan(c + d * x)))
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    for x0 in (0.21, 0.77, 1.1)
        @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
    end
end

# radicals of a + i a tan(c + d x) (stratified scan of 2026-11-05: samples 1766-1810, 1835-1859): t = tan(c + d x)
# (steps MR, TQ), then u = (a + i a t)^(1/n) over ℚ(i) (step LC); i written as I or as √-1 (as the scan writes it);
# two radicands that merge into a real one, (c - i c t)(a + i a t) = a c (1 + t²)
@testset "radicals of a + i a tan(c + d x) (steps LC, TQ)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    cfix(ex) = ex == :(sqrt(-1)) || ex === :I ? im : ex isa Expr ? Expr(ex.head, map(cfix, ex.args)...) : ex
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = 1.3), :(c = 0.4), :(d = 1.7), :(e = 0.2),
                                             :(f = 0.9), :(A = 0.6), :(B = -1.1)), cfix(e)))
    for g in (:(sqrt(1 + I * tan(x))),
              :(1 / (a + I * a * tan(c + d * x)) ^ (4 // 3)),
              :(tan(c + d * x) ^ 3 / sqrt(a + I * a * tan(c + d * x))),
              :((a + I * a * tan(c + d * x)) ^ (3 // 2) * (A + B * tan(c + d * x))),
              :(cos(c + d * x) ^ 4 / (a + I * a * tan(c + d * x)) ^ (3 // 2)),
              :(cot(c + d * x) ^ 2 * sqrt(a + sqrt(-1) * a * tan(c + d * x))),
              :(cot(c + d * x) ^ 2 / (a + sqrt(-1) * a * tan(c + d * x)) ^ (5 // 2)),
              :(sqrt(c - sqrt(-1) * c * tan(e + f * x)) / (a + sqrt(-1) * a * tan(e + f * x)) ^ (7 // 2)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (0.3, 1.1, 2.2, -0.7)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(g, x0); rtol = 1e-5)
        end
    end
    # SymEngine: its answers have complex numbers such as -1/2*im as leaves (step CI's check evaluates them)
    x, a, c, d = SymEngine.symbols("x a c d")
    for g in (sqrt(1 + SymEngine.IM * tan(x)), cot(c + d * x) ^ 2 * sqrt(a + SymEngine.IM * a * tan(c + d * x)))
        F = Risch.risch_integrate(g, x)
        for x0 in (0.7, -0.4)
            @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(F, x) - g, x => x0, a => 1.3, c => 0.4, d => 1.7))) < 1e-10
        end
    end
end

# odd and fractional powers of sec(c + d x) with radicals of a + i a tan(c + d x) (stratified sample 1767-1782): one
# radical V of w̄, w or w/w̄ (w = 1 + i tan), a product of the integrand's radicals (step TS); checked where sec < 0 too
@testset "powers of sec with radicals of a + i a tan(c + d x) (step TS)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    cfix(ex) = ex == :(sqrt(-1)) || ex === :I ? im : ex isa Expr ? Expr(ex.head, map(cfix, ex.args)...) : ex
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = 1.3), :(c = 0.4), :(d = 1.7), :(e = 0.2)),
                                     cfix(e)))
    for g in (:(sec(x) * sqrt(1 + I * tan(x))),
              :(sec(c + d * x) ^ 3 * (a + I * a * tan(c + d * x)) ^ (3 // 2)),
              :((e * sec(c + d * x)) ^ (5 // 2) * (a + sqrt(-1) * a * tan(c + d * x)) ^ (3 // 2)),
              :(1 / ((e * sec(c + d * x)) ^ (3 // 2) * sqrt(a + I * a * tan(c + d * x)))),
              :(1 / ((e * cos(c + d * x)) ^ (7 // 2) * sqrt(a + I * a * tan(c + d * x)))))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (0.3, 1.1, 2.2, -0.7, 3.0)                 # (sec(0.4 + 1.7·2.2) < 0)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(g, x0); rtol = 1e-5)
        end
    end
    # √(e sec) (a + i a tan) is elliptic ((P, Q) = (5/4, 1/4)): not this step's
    @test Risch.integrate_sec_tan_radicals(:(sqrt(e * sec(c + d * x)) * (a + I * a * tan(c + d * x))), :x;
                                           build = build, lift = identity) === nothing
end

# RootSum answers with parameters, evaluated at parameter values: F(x => a, b => 1.5, …)
@testset "RootSum answers evaluated at parameter values" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    # (even quartics take step BR's closed form instead: x²/(a + b x² + c x⁴)², cos(x)⁴/(a + b cos x + c cos² x),
    # (A + B x)/((a + b x + c x²)² √x), checked there)
    for (f, pv) in ((:(x ^ 2 / (a + b * x + c * x ^ 4) ^ 2), (:a => 1.13, :b => 2.13, :c => 3.13)),
                    (:((A + B * x) / ((a + b * x + c * x ^ 3) * sqrt(x))), (:A => 1.13, :B => 2.13, :a => 3.13, :b => 4.13, :c => 5.13)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Risch.IntegralWithRootSums
        ev(x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), (:($(p.first) = $(p.second)) for p in pv)...), f))
        for x0 in (0.3, 0.9)
            @test isapprox((F(:x => x0 + 1e-5, pv...) - F(:x => x0 - 1e-5, pv...)) / 2e-5, ev(x0); rtol = 1e-6)
        end
    end
    F = Risch.risch_integrate(:(1 / (x ^ 4 + a * x + b)), :x; build = build, lift = identity)
    @test_throws Risch.RischError F(0.5)                                  # (no value for a)
    @test_throws Risch.RischNotImplemented F(:x => 0.5, :a => 1.0im, :b => 2.0)
    x = SymEngine.symbols(:x); a, b = SymEngine.symbols(:a), SymEngine.symbols(:b)
    G = Risch.risch_integrate(1 / (x ^ 4 + a * x + b), x)
    @test isapprox((G(x => 1.0 + 1e-5, a => 1.0, b => 3.0) - G(x => 1.0 - 1e-5, a => 1.0, b => 3.0)) / 2e-5, 1 / 5; rtol = 1e-6)
    # a scaled RootSum whose factor is not real at these parameter values (√(a/c)/√a at c < 0, the remainder of sample 929):
    # Re(c R), not c·Re(R), which was imaginary and read 0, so that F′ = 0 there
    f = :(1 / ((d + e * x + f * x ^ 2) * sqrt(a + c * x ^ 2)))
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test F isa Risch.IntegralWithRootSums
    for pv in ((:a => 1.13, :c => 2.13, :d => 3.13, :e => 4.13, :f => 5.13), (:a => 1.13, :c => -2.13, :d => 3.13, :e => -4.13, :f => 5.13),
               (:a => -1.13, :c => 2.13, :d => -3.13, :e => 4.13, :f => -5.13))
        ev(x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), (:($(p.first) = $(p.second)) for p in pv)...),
                                      :(1 / ((d + e * x + f * x ^ 2) * sqrt(complex(a + c * x ^ 2))))))
        for x0 in (0.31, -0.43, 1.37)
            v = ev(x0)
            abs(imag(v)) > 1e-12 && continue                                # (where the integrand is real)
            @test isapprox((F(:x => x0 + 1e-5, pv...) - F(:x => x0 - 1e-5, pv...)) / 2e-5, real(v); rtol = 1e-6)
        end
    end
end

# SymPy #25457, #26116, #26249: an unknown function is refused with the subterm named (`term`), so that a caller can
# keep it as an unevaluated integral without reading the message
@testset "unknown functions: the refusal names the subterm" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for (f, t) in ((:(f(x) + x), :(f(x))), (:(x * p(x)), :(p(x))), (:(sin(x) * g(x) ^ 2), :(g(x))))
        e = try
            Risch.risch_integrate(f, :x; build = build, lift = identity)
        catch err
            err
        end
        @test e isa Risch.RischNotImplemented && e.term == t
    end
    @test Risch.RischNotImplemented("a message").term === nothing
end

# scan errors (stratified Rubi sample 148-150, 2269): refusals, not a stack overflow (step LL: rw recursed on √-1, a
# radical of its own), a RischError (step NR: i in x = (u^Q - b)/a) or a DomainError (step RC: x^(km/2) with k < 0)
@testset "scan errors: clean refusals (samples 148-150, 2269)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for f in (:(1 / ((a - sqrt(-1) * a * x) ^ (3 / 4) * (a + sqrt(-1) * a * x) ^ (7 / 4))),
              :(1 / ((a - sqrt(-1) * a * x) ^ (13 / 4) * (a + sqrt(-1) * a * x) ^ (9 / 4))),
              :(1 / (a + b * cos(c + d * x) * sin(c + d * x)) ^ (5 / 2)))
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x; build = build, lift = identity)
    end
end

# rational functions of tan with parameters (stratified-scan timeouts in 4.3 Tangent): real poles of g(s) at s = 0
# (cot, csc) with log w²/2 (step TP), parameter residues by the full route with the atan jump correction (step TQ2),
# no step TB with three or more parameters, Bioche's symmetry tests as cross products
@testset "rational functions of tan with parameters (steps TP, TQ2)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(b = 1.3), :(c = -0.4), :(d = 0.9),
                                                :(e = 0.3), :(f = 1.1)), e))
    for f in (:(cot(x) ^ 2 / (2 + 3 * tan(x) ^ 2)), :(cot(x) ^ 2 / (a + b * tan(x) ^ 2)), :(csc(x) ^ 4 / (a + b * tan(x) ^ 2) ^ 2),
              :(cot(e + f * x) ^ 6 / (a + b * tan(e + f * x) ^ 2) ^ 2), :((a + b * tan(x)) ^ 3 * (c + d * tan(x)) ^ 2),
              :(1 / (a + b * tan(x) ^ 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (0.2, 0.9, 1.7, 2.6, -0.8, 4.0)          # (both sides of the poles of tan and cot)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5, atol = 1e-7)
        end
    end
    # the antiderivative is continuous where tan jumps (x = π/2) when the integrand is: the jump correction
    f = :(1 / (a + b * tan(x) ^ 2))
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test isapprox(ev(F, pi / 2 + 1e-7), ev(F, pi / 2 - 1e-7); atol = 1e-5)
end

# SymPy round 7: erf of a complex shift (step GT, #21362, #21041); inverse trigonometric and nested constants as opaque
# constants (step OC, #21024, #21034); the numeric check at a high frequency (#21741); every x-free factor out of the
# integral when the field refuses (step FX, #22075)
@testset "SymPy round 7: complex Gaussians, opaque constants, high frequencies" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(erf = SpecialFunctions.erf), :(erfi = SpecialFunctions.erfi),
                                                :(x = $x0), :(a = 0.7)), e))
    dcheck(f, F) = all(x0 -> isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, complex(x0)); rtol = 1e-6, atol = 1e-9),
                       (0.3, 1.2, -0.8, 2.1))
    for f in (:(sin(x) * exp(-x ^ 2)), :(sin(2x) * exp(-x ^ 2)), :(cos(x) * exp(-x ^ 2)), :(exp(-x ^ 2 + 2im * x)),
              :(x ^ 2 * cos(3x + 1) * exp(-2 * x ^ 2 + x)), :(sin(x) ^ 2 * exp(-x ^ 2)), :(exp(x ^ 2) * cos(x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("erf", string(F)) && dcheck(f, F)
    end
    # the elementary part in real form: no i outside the erf terms
    F = Risch.risch_integrate(:(x * exp(-x ^ 2) * sin(x)), :x; build = build, lift = identity)
    @test occursin("-1//2 * exp(-1 * x ^ 2) * sin(x)", string(F))
    for (f, c) in ((:(x / (atan(4) + x)), "atan(4)"), (:(x / (asin(5) + x)), "asin(5)"), (:(x / (acos(1 // 3) + x)), "acos(1 // 3)"),
                   (:(x / (asinh(4) + x)), "asinh(4)"), (:((x + cosh(cos(4))) / (x * (x + 1 / (12x)))), "cosh(cos(4))"),
                   (:(x * exp(sin(1))), "exp(sin(1))"))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        # (asin 5 is not real: the exact answer instead of the Float64 check)
        @test c == "asin(5)" ? string(F) == "x + (-1 * asin(5)) * log(asin(5) + x)" : occursin(c, string(F)) && dcheck(f, F)
    end
    @test string(Risch.risch_integrate(:(x ^ 2 * atanh(1 // 3)), :x; build = build, lift = identity)) == "(1//6 * log(2)) * x ^ 3"
    # √2 beside a parameter and the √π of the erf (SymJ writes 1/√(2π) as √2/(2√π))
    for f in (:(sqrt(2) * (x + a) ^ 2 * exp(-x ^ 2 / 2)), :(sqrt(2) * (x + a) ^ 2 * exp(-x ^ 2 / 2) / sqrt(pi)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test dcheck(f, F)
    end
    F = Risch.risch_integrate(:(exp(-40000im * x * z)), :z; build = build, lift = identity)
    @test occursin("40000", string(F))
    z = SymEngine.symbols("z"); y = SymEngine.symbols("y")
    g = exp(-40000 * SymEngine.IM * y * z)
    G = Risch.risch_integrate(g, z)
    @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(G, z) - g, y => 0.7, z => 0.3))) < 1e-6
    w = SymEngine.symbols("w")
    g = w / (atan(SymEngine.Basic(4)) + w)
    G = Risch.risch_integrate(g, w)
    @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(G, w) - g, w => 0.9))) < 1e-10
end

# √(a + b tan L) with parameters: in u = √(a + b t) (t = tan L, step TQ) the factor 1 + t² is the even quartic
# (u² - a)² + b², in real form over ℚ(a, b) (step BQP); its part split off the rest of the integrand (step TQS)
@testset "radicals of a + b tan with parameters (steps BQP, TQS)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, b0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(b = $b0), :(c = -0.4), :(d = 0.9),
                                                :(A = 0.6), :(B = -1.7)), e))
    # the even quartic alone, over ℚ(a, b)
    for f in (:(w ^ 2 / ((w ^ 2 - a) ^ 2 + b ^ 2)), :(1 / ((w ^ 2 - a) ^ 2 + b ^ 2)), :((w ^ 3 + w + 1) / (w * ((w ^ 2 - a) ^ 2 + b ^ 2))))
        F = Risch.risch_integrate(f, :w; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        evw(e, w0) = Core.eval(Main, Expr(:let, Expr(:block, :(w = $w0), :(a = 0.7), :(b = 1.3)), e))
        for w0 in (0.3, 1.1, 0.7, 2.4)                   # (w > 0: log w in the third)
            @test isapprox((evw(F, w0 + 1e-6) - evw(F, w0 - 1e-6)) / 2e-6, evw(f, w0); rtol = 1e-5, atol = 1e-7)
        end
    end
    for f in (:(sqrt(a + b * tan(x))), :(1 / sqrt(a + b * tan(x))), :(sqrt(a + b * tan(c + d * x))),
              :(cot(x) ^ 3 * sqrt(a + b * tan(x))), :(tan(x) ^ 4 / (a + b * tan(x)) ^ (5 / 2)),
              :(cot(x) / sqrt(a + b * tan(x))), :(cot(x) ^ 2 / (a + b * tan(x)) ^ (5 / 2)),
              :(cot(x) ^ 3 * (A + B * tan(x)) / (a + b * tan(x)) ^ (3 / 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for b0 in (1.3, 2.2), x0 in (0.2, 0.9, 1.2, 4.0, -2.5)       # (a + b tan > 0 there)
            @test isapprox((ev(F, x0 + 1e-6, b0) - ev(F, x0 - 1e-6, b0)) / 2e-6, ev(f, x0, b0); rtol = 1e-5, atol = 1e-7)
        end
    end
end

# two radicands a₁ + b₁ tan, a₂ + b₂ tan to odd powers of their square roots: u = √L₁/√L₂ (step TR), the image of
# 1 + t² an even quartic in u whose 4γ - β² is the square 4(a₁b₂ - a₂b₁)² (step BQP)
@testset "two radicands of a + b tan (step TR)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(b = 1.3), :(c = 0.4), :(d = 0.9),
                                                :(A = 0.6), :(B = -1.7)), e))
    for f in (:(sqrt(tan(x)) * sqrt(1 + tan(x))), :(sqrt(tan(x)) * (a + b * tan(x)) ^ (5 / 2)),
              :(1 / (sqrt(tan(x)) * (a + b * tan(x)) ^ (3 / 2))), :(1 / (tan(x) ^ (3 / 2) * (a + b * tan(x)) ^ (5 / 2))),
              :((A + B * tan(x)) / (tan(x) ^ (3 / 2) * (a + b * tan(x)) ^ (5 / 2))),
              :((a + b * tan(x)) ^ (3 / 2) / (c + d * tan(x)) ^ (3 / 2)), :(1 / (sqrt(c + d * tan(x)) * (a + b * tan(x)) ^ (5 / 2))),
              :((a + b * tan(2x + 1)) ^ (3 / 2) / sqrt(tan(2x + 1))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (0.3, 0.9, 1.2, 4.0)                    # (tan x > 0, every radicand positive)
            occursin("2x", string(f)) && (x0 = (x0 - 1) / 2 + π / 2)   # (tan(2x + 1) = tan x0 > 0 there)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# SymPy round 8: ∫ erf(u) e^w with mismatched Gaussians decided non-elementary, not by parts back and forth (#19846);
# exp(α + iβ) as exp(α) exp(iβ) (step EC, #20034); Ei((n + 1) log x) for x^n/log x with a symbolic n (#20740)
@testset "SymPy round 8: erf by parts, complex exponentials, Ei of a log" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(erf = SpecialFunctions.erf), :(expinti = SpecialFunctions.expinti),
                                                :(x = $x0), :(z = $x0), :(n = 0.7), :(a = 0.7)), e))
    dcheck(f, F, pts) = all(x0 -> isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6), pts)
    for f in (:(erf(x - 1) * exp(-x ^ 2)), :(erf(x) * exp(-(x - 1) ^ 2)), :(erf(x) * exp(-x ^ 2 / 2)), :(erfi(x) * exp(x ^ 2 + x)))
        @test_throws Risch.NotElementary Risch.risch_integrate(f, :x; build = build, lift = identity)
    end
    for f in (:(erf(x) * exp(-x ^ 2)), :(erf(2x + 1) * exp(-(2x + 1) ^ 2)), :(erf(x) * exp(x)))   # (still by parts)
        @test dcheck(f, Risch.risch_integrate(f, :x; build = build, lift = identity), (0.3, 1.1, -0.8))
    end
    for f in (:(exp((1 + im) * z)), :(exp(z + 2im * z)), :(z * exp((2 - 3im) * z)), :(exp(a * z + im * z)))
        F = Risch.risch_integrate(f, :z; build = build, lift = identity)
        @test dcheck(f, F, (0.3, 1.1, -0.8))
    end
    for (f, s) in ((:(x ^ n / log(x)), "expinti((1 + n) * log(x))"), (:(x ^ n / log(x) ^ 2), "expinti((1 + n) * log(x))"),
                   (:(x ^ n / log(x) ^ 3), "expinti((1 + n) * log(x))"), (:(x ^ (n - 1) / log(x)), "expinti(n * log(x))"))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin(s, string(F)) && dcheck(f, F, (0.4, 1.7, 2.9))
    end
    # SymEngine (no expinti for its terms: the answer kept as an Expr by the special-function fallback)
    x, z, n = SymEngine.symbols("x z n")
    for g in (exp((1 + SymEngine.IM) * z), exp(z + 2 * SymEngine.IM * z))
        G = Risch.risch_integrate(g, z)
        @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(G, z) - g, z => 1.3))) < 1e-10
    end
    @test occursin("expinti((1 + n) * log(x))", string(Risch.risch_integrate(x ^ n / log(x), x)))
end

# SymJ: x^(p/q)/log x (x = eᵘ gives exp(u)^(p/q), an InexactError in gamma_factors): Ei((p/q + 1) log x), and
# ∫₀¹ (√x - 1)/log x = log(3/2) from Ei((3/2) log x) - Ei(log x)
@testset "x^(p/q)/log x: Ei((p/q + 1) log x)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(expinti = SpecialFunctions.expinti), :(x = $x0)), e))
    dcheck(f, F, pts) = all(x0 -> isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6), pts)
    for (f, s) in ((:(x ^ (3 // 2) / log(x)), "expinti(5//2 * log(x))"), (:(sqrt(x) / log(x)), "expinti(3//2 * log(x))"),
                   (:(x ^ (1 // 2) / log(x)), "expinti(3//2 * log(x))"), (:(x ^ (-1 // 2) / log(x)), "expinti(1//2 * log(x))"),
                   (:((sqrt(x) - 1) / log(x)), "expinti(3//2 * log(x))"), (:(x ^ (1 // 3) / log(x) ^ 2), "expinti(4//3 * log(x))"))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin(s, string(F)) && dcheck(f, F, (0.4, 1.7, 2.9))
    end
    F = Risch.risch_integrate(:((sqrt(x) - 1) / log(x)), :x; build = build, lift = identity)
    @test isapprox(ev(F, 1 - 1e-9) - ev(F, 1e-12), log(3 / 2); atol = 1e-6)
    x = SymEngine.symbols("x")
    @test occursin("expinti", string(Risch.risch_integrate(x ^ (3 // 2) / log(x), x)))
end

# one radicand a + b tan + c tan² (step TQR): S(t)/√Q split over t, 1 + t², Q; the 1 + t² part from ∫ dt/((t - i)√Q)
# in real form (√(a - c + ib) = P + iP′, Rubi 4.3.9's √(a - c ± √((a - c)² + b²))), the t-poles by ln|…| forms
@testset "a + b tan + c tan² under a square root (step TQR)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, p) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = $(p[1])), :(b = $(p[2])), :(c = $(p[3]))), e))
    dcheck(f, F, ps) = all(p -> all(x0 -> isapprox((ev(F, x0 + 1e-6, p) - ev(F, x0 - 1e-6, p)) / 2e-6, ev(f, x0, p); rtol = 1e-5),
                                    (0.3, 0.9, 1.2, 4.0, -0.4)), ps)
    # (b² > 4ac too where the answer is TQR's alone; the polynomial and Q-power parts follow step PR's 4ac > b²)
    for (f, ps) in ((:(1 / sqrt(a + b * tan(x) + c * tan(x) ^ 2)), ((0.7, 0.5, 0.4), (0.7, 1.3, 0.4), (2.0, -0.5, 1.5))),
                    (:(cot(x) / sqrt(a + b * tan(x) + c * tan(x) ^ 2)), ((0.7, 0.5, 0.4), (0.7, 1.3, 0.4))),
                    (:(cot(x) ^ 2 * sqrt(a + b * tan(x) + c * tan(x) ^ 2)), ((0.7, 0.5, 0.4), (2.0, -0.5, 1.5))),
                    (:(tan(x) ^ 5 / (a + b * tan(x) + c * tan(x) ^ 2) ^ (3 / 2)), ((0.7, 0.5, 0.4),)),
                    (:(sqrt(a + b * tan(x) + c * tan(x) ^ 2) * tan(x) ^ 5), ((0.7, 0.5, 0.4),)),
                    (:(1 / sqrt(2 + 3 * tan(x) + 5 * tan(x) ^ 2)), ((0, 0, 0),)),        # (no RootSum: TQ first)
                    (:(cot(2x + 1) / sqrt(1 + tan(2x + 1) + tan(2x + 1) ^ 2)), ((0, 0, 0),)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        @test dcheck(f, F, ps)
    end
end

# a radicand of degree 4 in tan with parameters (Rubi 4.3.9, cot² √(a + b tan² + c tan⁴): EllipticE, F, Π): step TQ's
# refusal final, in seconds (steps US, MR and TS2 over ℚ(a, …, e) ran for minutes); with numbers, NotElementary
# (hyperelliptic Jacobian); the elementary ones (an odd tan, u = tan²) still found
@testset "a + b tan² + c tan⁴ under a square root (step TQ final)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for f in (:(cot(d + e * x) ^ 2 * sqrt(a + b * tan(d + e * x) ^ 2 + c * tan(d + e * x) ^ 4)),
              :(sqrt(a + b * tan(x) ^ 2 + c * tan(x) ^ 4)))
        t = @elapsed err = try
            Risch.risch_integrate(f, :x; build = build, lift = identity)
        catch e
            e
        end
        @test err isa Risch.RischNotImplemented && startswith(err.msg, Risch.TAN_ELLIPTIC_MSG)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
    end
    @test_throws Risch.NotElementary Risch.risch_integrate(:(cot(x) ^ 2 * sqrt(2 + 3 * tan(x) ^ 2 + 5 * tan(x) ^ 4)), :x;
                                                           build = build, lift = identity)
    # (still integrated by step TQ's route, u = tan²; its answer follows step PR's sign convention for the parameters)
    @test Risch.risch_integrate(:(tan(x) / sqrt(a + b * tan(x) ^ 2 + c * tan(x) ^ 4)), :x; build = build, lift = identity) isa Expr
end

# SymPy round 9: integrate without a variable is an error, not the integrand back (#18036 batch); a Julia number
# integrand in a definite integral (#18631); atan(r/√(d² + s²))/(d² + s²)^(3/2) (#19188), once step PR's answer with a
# RootSum, is elementary since by parts writes atan's √(d² + s²) with Q's √(1 + (s/d)²) (`align_radicals`, sample 2306)
@testset "SymPy round 9: no variable, number integrands, a parameter radical" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    @test_throws ArgumentError integrate(:(sin(x)))
    @test_throws ArgumentError integrate(:(x ^ 2 + 1))
    @test integrate(0, (:x, 0, 1)) == 0
    @test integrate(0.0, (:x, 0, 1)) == 0.0
    x = SymEngine.symbols("x")
    @test_throws ArgumentError integrate(sin(x))
    @test integrate(0, (x, 0, 1)) == 0
    @test SymEngine.N(integrate(1, (x, 0, 1))) == 1
    for f in (:(-r * atan(r / sqrt(d ^ 2 + s ^ 2)) / (2 * (d ^ 2 + s ^ 2) ^ (3 // 2))),
              :(atan(1 / sqrt(d ^ 2 + s ^ 2)) / (d ^ 2 + s ^ 2) ^ (3 // 2)))
        F = Risch.risch_integrate(f, :s; build = build, lift = identity)
        @test F isa Expr
        # (d of either sign: √(d²) in the answer)
        for (d, r) in ((13 // 10, 7 // 10), (-13 // 10, 7 // 10)), s0 in (0.3, 1.1, -0.7, 2.5)
            ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(d = $d), :(r = $r), :(s = $t)), e))
            @test isapprox((ev(F, s0 + 1e-5) - ev(F, s0 - 1e-5)) / 2e-5, ev(f, s0); rtol = 1e-6)
        end
    end
end

# SymPy round 10 (#16951): a symbol named E is a symbol, not Euler's number (a leaf printed E is e only when it is the
# term type's own exp(1): SymEngine's E; Expr's e is :ℯ)
@testset "SymPy round 10: a symbol named E" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    @test !Risch.is_e_const(:E) && Risch.is_e_const(:ℯ)
    @test string(Risch.risch_integrate(:(1 / (E - x)), :x; build = build, lift = identity)) == "-1 * log(-1 * E + x)"
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(E = 0.7)), e))
    # (at a point where each answer is real: log(x - E) for x > E, √(2(E - x)) for x < E)
    for (f, x0) in ((:(exp(E * x)), -0.4), (:(1 / (E - x)), 1.5), (:(sqrt(2 * (E - x))), -0.4))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
    end
    x, E = SymEngine.symbols("x E")
    @test !Risch.is_e_const(E) && Risch.is_e_const(SymEngine.E)
    for f in (exp(E * x), 1 / (E - x))
        F = Risch.risch_integrate(f, x)
        @test abs(SymEngine.N(SymEngine.subs(SymEngine.diff(F, x) - f, x => -0.4, E => 0.7))) < 1e-10
    end
    # Euler's number itself still is e
    @test occursin("exp(1)", string(Risch.risch_integrate(1 / (SymEngine.E - x), x)))
end

# a factor that is a sum of atans (SymJ's (1/x)(atan(4x) - atan(2x)), SymPy #17058), refused whole ("not decided with
# atan in the tower"): term by term (distribute_sum_factor, with differences and nested sums flattened)
@testset "a sum of atans as a factor, term by term" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    Main.eval(:(const impolylog = $(Risch.impolylog)))
    ev(e, x0) = Core.eval(Main, Expr(:let, :(x = $x0), e))
    for f in (:((1 / x) * (atan(4x) - atan(2x))), :((1 / x) * ((atan(3x) + atan(x)) - atan(2x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("impolylog", string(F))
        for x0 in (0.3, 1.1, 2.4)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    x = SymEngine.symbols("x")
    @test occursin("impolylog", string(Risch.risch_integrate((1 / x) * (atan(4x) - atan(2x)), x)))
end

# a symbolic power of a function of tan L (Rubi 4.3: (a + b tan(e + f x))ᵐ/(c + d tan(e + f x))², tanᵐ(…)/√(a + b tan)):
# in t = tan L first, before step SL (the tower over ℚ(i)(a, …, m) did not finish), the decision final
@testset "symbolic powers of tan (step TQ first, decided in t)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for f in (:((a + b * tan(e + f * x)) ^ m / (c + d * tan(e + f * x)) ^ 2),
              :((tan(c + d * x) ^ m * (A + B * tan(c + d * x) + C * tan(c + d * x) ^ 2)) / sqrt(a + b * tan(c + d * x))))
        t = @elapsed err = try
            Risch.risch_integrate(f, :x; build = build, lift = identity)
        catch e
            e
        end
        @test err isa Risch.NotElementary && startswith(err.msg, Risch.TAN_SYMBOLIC_NE)
        @test t < 300                 # (a regression to a timeout, not a speed bound: macOS CI took 94 s)
    end
    # the elementary ones still found
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 0.7), :(b = 1.3), :(m = 0.6), :(c = 0.2), :(d = 1.1)), e))
    for f in (:(tan(x) ^ m * sec(x) ^ 2), :((a + b * tan(c + d * x)) ^ m * sec(c + d * x) ^ 2), :(tan(x) ^ (m + 1) + tan(x) ^ (m - 1)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.3, 0.9, 1.2)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5)
        end
    end
end

# SymPy round 11: a ratio of float exponents with huge terms refused at once, then term by term (#15498); a sum with a
# RootSum term by term (#15726); exp of a sum with a part free of the variable split (step EK, #15648); radicals of
# log x by x = eᵘ (step LU, #15640); a complex Gaussian, cos(x²) e^(-x²) (step GT, #15292)
@testset "SymPy round 11: float exponents, RootSum sums, exp splits, √log, complex Gaussians" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, v, ps...) = Core.eval(Main, Expr(:let, Expr(:block, :($v = $x0), :(erf = SpecialFunctions.erf),
                                                       :(erfi = SpecialFunctions.erfi), ps...), e))
    dcheck(f, F, v, pts, ps...) = all(x0 -> isapprox((ev(F, x0 + 1e-6, v, ps...) - ev(F, x0 - 1e-6, v, ps...)) / 2e-6,
                                                       ev(f, x0, v, ps...); rtol = 1e-6), pts)
    t = @elapsed F = Risch.risch_integrate(:(2.0 - 3.0 * exp(-1.66666666666667 * s) - 4.0 * exp(-s / 120)), :s;
                                           build = build, lift = identity)
    @test t < 30 && dcheck(:(2.0 - 3.0 * exp(-1.66666666666667 * s) - 4.0 * exp(-s / 120)), F, :s, (0.3, 1.1, 2.4))
    f = :(a1 / (V - b) - a2 / (V ^ 2 + 2b * V - b ^ 2) - a3 / V)
    F = Risch.risch_integrate(f, :V; build = build, lift = identity)
    @test !(F isa Risch.IntegralWithRootSums) &&
          dcheck(f, F, :V, (1.3, 2.1, 4.0), :(a1 = 0.7), :(a2 = 1.3), :(a3 = -0.4), :(b = 0.6))
    f = :((1 - exp(-c * y)) * (1 - exp(-c * (x - y))))
    F = Risch.risch_integrate(f, :y; build = build, lift = identity)
    @test dcheck(f, F, :y, (0.3, 1.1, 2.4), :(c = 0.7), :(x = 1.3))
    for f in (:(sqrt(log(x)) / x ^ 2), :(1 / (x ^ 2 * sqrt(log(x)))), :(x * sqrt(log(x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("erf", string(F)) && dcheck(f, F, :x, (1.3, 2.1, 4.0))
    end
    for f in (:(exp(-x ^ 2) * cos(x ^ 2)), :(exp(-x ^ 2) * sin(x ^ 2)), :(cos(x ^ 2)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("erf", string(F)) &&
              all(x0 -> isapprox((ev(F, complex(x0 + 1e-6), :x) - ev(F, complex(x0 - 1e-6), :x)) / 2e-6, ev(f, x0, :x); rtol = 1e-6),
                  (0.3, 1.1, -0.8))
    end
end

# two radicands over ℚ(i) (step TR, Rubi 4.3 (A + B tan)/(cot^(5/2) (a + i a tan)^(5/2))): √cot = σ/√tan with
# σ = √(1/t)√t = ±1, then u = √L₁/√L₂ and each part as g_re + i g_im; the answer times σ holds where tan < 0 too
@testset "two radicands over ℚ(i), √cot as σ/√tan (step TR)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    cfix(ex) = ex === :I ? im : ex isa Expr ? Expr(ex.head, map(cfix, ex.args)...) : ex
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(x0))), :(a = 1.3), :(A = 0.6), :(B = -1.1), :(c = 0.4),
                                                :(d = 1.7)), cfix(e)))
    for (f, pts) in ((:((A + B * tan(c + d * x)) / (cot(c + d * x) ^ (5 / 2) * (a + I * a * tan(c + d * x)) ^ (5 / 2))), (0.3, 0.6, 2.0, -0.4)),)
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in pts
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
end

# the numeric check evaluates in ComplexF64: a real-only special function (SpecialFunctions' expinti, sinint, cosint:
# no Complex methods) is called with the real parts of real arguments, so an answer with it is checked, not rejected
# for throwing at every point (Apostol 165 with SymbolicUtils terms, ℯᵗ log(1 + t), since the stricter check of #117)
@testset "numeric check of answers with real-only special functions" begin
    f = :(exp(t) * log(1 + t))
    G = :(exp(t) * log(1 + t) - exp(-1) * expinti(1 + t))
    @test Risch.numeric_antiderivative(f, G, "t")
    @test !Risch.numeric_antiderivative(f, :(exp(t) * log(1 + t) + expinti(1 + t)), "t")   # (a wrong answer still fails)
    @test Risch.numeric_antiderivative(:(sin(t) / t), :(sinint(t)), "t")
end

# products of sines and cosines of rational multiples of one frequency over xᵐ (step TX): the Borwein integrals
# Bₖ = Π_{i = 1, 3, …, 2k-1} sin(x/i)/(x/i), to a sum by product-to-sum, each term by parts to Si, Ci (the tower took
# exp(i x/L), L = lcm(1, 3, …): B₄ for minutes, B₅ refused). ∫₀^∞ Bₖ = π/2 for k ≤ 7, and π/2 - 2.31…·10⁻¹¹ for k = 8,
# from the answer: Si → π/2 at ∞, and at ε → 0 (the x^(1-m) terms cancel) in BigFloat with Si, Ci by their series
@testset "Borwein integrals: trig products over xᵐ (step TX)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    Bk(k) = Expr(:call, :*, (:(sin(x / $i) / (x / $i)) for i in 1:2:(2k - 1))...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(sinint = SpecialFunctions.sinint),
                                                :(cosint = SpecialFunctions.cosint)), e))
    Fs = Dict{Int,Any}()
    for k in 1:8
        t = @elapsed F = Risch.risch_integrate(Bk(k), :x; build = build, lift = identity)
        Fs[k] = F
        @test t < 180 && occursin("sinint", string(F))
        for x0 in (2.3, 5.9)
            @test isapprox((ev(F, x0 + 1e-5) - ev(F, x0 - 1e-5)) / 2e-5, ev(Bk(k), x0); rtol = 1e-6, atol = 1e-9)
        end
    end
    setprecision(4096) do
        Si(z) = (s = zero(z); t = z; n = 0; while true; τ = t / ((2n + 1) * factorial(big(2n + 1))); s += τ;
                 abs(τ) < eps(z) && break; n += 1; t *= -z ^ 2; end; s)
        Ci(z) = (s = Base.MathConstants.eulergamma + log(z); n = 1; t = -z ^ 2; while true; τ = t / (2n * factorial(big(2n)));
                 s += τ; abs(τ) < eps(z) && break; n += 1; t *= -z ^ 2; end; s)
        sub(e, v) = e === :x ? v : e isa Expr ? Expr(e.head, map(a -> sub(a, v), e.args)...) : e
        hasx(e) = e === :x || (e isa Expr && any(hasx, e.args))
        cval(e) = Core.eval(Main, e) * big(1)
        lim∞(e) = !hasx(e) ? cval(e) : !(e isa Expr && e.head === :call) ? big(0) : e.args[1] === :sinint ? big(π) / 2 :
                  e.args[1] === :+ ? sum(lim∞(a) for a in e.args[2:end]) :
                  e.args[1] === :* ? (xs = [a for a in e.args[2:end] if hasx(a)];
                                      length(xs) == 1 ? prod((cval(a) for a in e.args[2:end] if !hasx(a)); init = big(1)) * lim∞(xs[1]) : big(0)) :
                  big(0)
        at(e, v) = Core.eval(Main, Expr(:let, Expr(:block, :(sinint = $Si), :(cosint = $Ci)), sub(e, v)))
        ε = big(10) ^ -12
        for (k, δ) in ((7, big(0)), (8, big(π) * (big(1) // 2 - big(467807924713440738696537864469) // big(935615849440640907310521750000))))
            v = lim∞(Fs[k]) - at(Fs[k], ε) + ε                 # (+ ε: ∫₀^ε Bₖ ≈ ε)
            @test abs(v - (big(π) / 2 - δ)) < 1e-20
        end
    end
end

# no spurious jumps of tan(u/2) (Jeffrey and Rich, ACM TOMS 20 (1994)): with a parameter, 1/(a + cos x) by s = tan(x/2) had
# a RootSum whose real form 2/√(a² - 1) atan(tan(x/2)…) jumped by -2π/√(a² - 1) at x = π; the full route's atans get the
# correction J (x/2 - atan(tan(x/2))) (step TQ2 for s = tan(u/2)). The answers are continuous where the integrand is
@testset "no spurious jumps at the poles of tan(x/2) (Weierstrass substitution)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, a) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = $a)), e))
    jump(F, p, a) = ev(F, p + 1e-9, a) - ev(F, p - 1e-9, a)
    for f in (:(1 / (a + cos(x))), :(1 / (a + sin(x))), :(cos(x) / (a + cos(x))), :(1 / (a + cos(2x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for a in (1.3, 2.5)                              # (a > 1: no real poles)
            @test all(p -> abs(jump(F, p, a)) < 1e-6, (-π, π / 2, π, 3π / 2, 3π))
            @test isapprox((ev(F, 2.0 + 1e-6, a) - ev(F, 2.0 - 1e-6, a)) / 2e-6, ev(f, 2.0, a); rtol = 1e-6)
        end
    end
    for f in (:(1 / (2 + cos(x))), :(1 / (5 - 4cos(x))), :(1 / (3 + 2cos(x) + sin(x))))   # (already continuous)
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test all(p -> abs(jump(F, p, 0)) < 1e-6, (-π, π, 3π))
    end
end

# a > b for a + b cos x (by the caller's sign oracle; undecided, the parameter values a = 1, b = 2 give the b > a forms
# with √(b² - a²)): atan forms with √(a² - b²), continuous at the poles of tan(x/2). The jump coefficient was read at
# increasing parameter values only (b > a, complex atan arguments), and missed atans inside products (1/(a + b cos x)²)
@testset "a > b: real and continuous answers for a + b cos x (sign oracle)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(a = 1.3), :(b = 0.7)), e))
    orac(p) = (v = ev(p, 0.0); v isa Real ? Int(sign(v)) : nothing)
    for f in (:(1 / (a + b * cos(x))), :(1 / (a + b * sin(x))), :(cos(x) / (a + b * cos(x))), :(1 / (a + b * cos(x))^2),
              :(sin(x)^2 / (a + b * cos(x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity, sign = orac)
        @test all(p -> abs(ev(F, p + 1e-9) - ev(F, p - 1e-9)) < 1e-6, (-π, π, 3π))
        @test all(x0 -> isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6), (0.5, 3.3))
    end
end

# step PW's sign: √(1 + cos x) = √2|cos(x/2)| integrated as G·sign(W) jumped at the zeros of W (by -4√2 at x = π, so
# ∫₀^2π gave 0, and SymJ's ∫∫ |e^(2πix) + e^(2πiy)| over the unit square 0 instead of 4/π). For W = a cos θ + b sin θ
# and equal jumps J, the staircase -(J/π)(θ - atan((a sin θ - b cos θ)/(a cos θ + b sin θ))) makes the answer continuous
@testset "continuous answers for √(1 ± cos x), √(1 ± sin x) (step PW)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0)), e))
    for (f, ps, I) in ((:(sqrt(1 + cos(x))), (-π, π, 3π), (0, 2π, 4sqrt(2))),
                       (:(sqrt(2 + 2 * cos(2 * pi * x))), (0.5, 1.5), (0, 1, 4 / π)),
                       (:(sqrt(1 - cos(x))), (0, 2π), (1, 1 + 2π, 4sqrt(2))),   # (W = sin(x/2): 0/0 at 0)
                       (:(sqrt(1 + sin(x))), (-π / 2, 3π / 2), (0, 2π, 4sqrt(2))),
                       (:(sqrt(1 - sin(x))), (π / 2,), (0, 2π, 4sqrt(2))),
                       (:(cos(x) * sqrt(1 + cos(x))), (π, 3π), (0, 2π, 4sqrt(2) / 3)),
                       (:(sqrt(1 + cos(x)) ^ 3), (π,), (0, 2π, 16sqrt(2) / 3)),
                       (:(sqrt(1 + cos(2x))), (π / 2, 3π / 2), (0, π, 2sqrt(2))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test all(p -> abs(ev(F, p + 1e-4) - ev(F, p - 1e-4)) < 1e-3, ps)
        @test all(x0 -> isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6), (0.4, 1.3, 2.2))
        @test isapprox(ev(F, I[2]) - ev(F, I[1]), I[3]; rtol = 1e-8)
    end
    # growing jumps (x√(1 + cos x)): no staircase, the answer as before
    F = Risch.risch_integrate(:(x * sqrt(1 + cos(x))), :x; build = build, lift = identity)
    @test !occursin("atan", string(F))
end

# SymPy round 13: integer powers beyond the tower's cap of 10_000 by the power rule (step BP, #12446); the branch of a
# symbolic power beside a log with a parameter (#12994, #14613): x^n is printed as x^n, not (a x)^n/a^n, and log(a x)
# is a level of its own, not log x + log a (both hold only up to 2πi: F' - f = -6.2i at a = -2, x = -3)
@testset "SymPy round 13: large integer powers, branches of symbolic powers" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    @test Risch.risch_integrate(:(x ^ 100000), :x; build = build, lift = identity) == :(x ^ 100001 / 100001)
    @test Risch.risch_integrate(:((2x) ^ 5638654), :x; build = build, lift = identity) == :((2x) ^ 5638655 / 11277310)
    F = Risch.risch_integrate(:(3 * (2x + 1) ^ 10001), :x; build = build, lift = identity)
    ev1(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0)), e))
    @test isapprox((ev1(F, big"-0.5" + big"1e-30") - ev1(F, big"-0.5" - big"1e-30")) / big"2e-30", 0; atol = 1e-20)
    @test occursin("10002", string(F))
    e = try Risch.risch_integrate(:(x ^ 10001 * (x + 1) ^ 10001), :x; build = build, lift = identity) catch err; err end
    @test e isa Risch.RischNotImplemented && occursin("exceeds 10000", e.msg)
    x = SymEngine.symbols(:x)
    @test string(Risch.risch_integrate(x ^ 100000, x)) == "(1/100001)*x^100001"
    for (f, vals) in ((:(x ^ n * log(a * x)), (:a => -2.0, :x => -3.0, :n => 0.5)),
                      (:(x ^ n * log(a * x)), (:a => -2.0, :x => -3.0, :n => 1 / 3)),
                      (:(x ^ n * log(a * x) ^ 2), (:a => -2.0, :x => -3.0, :n => 0.5)),
                      (:(x ^ n * log(a * x)), (:a => 2.0, :x => 3.0, :n => 0.5)),
                      (:((c * x) ^ m * (b * x ^ n) ^ p), (:c => -1.0, :x => -1.0, :m => 0.5, :b => 1.0, :n => 1.0, :p => 1.0)),
                      (:((c * x) ^ m * (b * x) ^ p), (:c => -1.0, :x => -1.3, :m => 0.5, :b => 2.0, :p => 0.3)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        env(x0) = Expr(:block, (:($(p.first) = $(p.first == :x ? x0 : complex(p.second))) for p in vals)...)
        ev(e, x0) = Core.eval(Main, Expr(:let, env(x0), e))
        x0 = complex(Dict(vals)[:x])
        @test abs((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6 - ev(f, x0)) < 1e-6
    end
    # the answer of #12994 has the user's log(a x) and x^n
    @test string(Risch.risch_integrate(:(x ^ n * log(a * x)), :x; build = build, lift = identity)) ==
          "((-1 / (1 + 2n + n ^ 2)) * x + ((1 / (1 + n)) * x) * log(a * x)) * x ^ n"
end

# a printed input term rebuilt with subtraction (reterm: (d + e x)^(-3 - 2p), KeyError :- from the OPS table); step PR's
# answer with a RootSum only as a last resort (atan(a x)/(c + d x²)^(7/2): by parts used a RootSum whose logs took the
# wrong branch at a = 1.13, c = 2.13, d = 3.13; the outermost retry with step PR deferred is elementary)
@testset "terms rebuilt with subtraction; step PR's RootSum answers last" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for (f, vals) in ((:((d + e * x) ^ (-3 - 2p) * (a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) ^ p),
                       (:a => 1.13, :b => 2.13, :d => 3.13, :e => 4.13, :p => 5.13)),
                      (:(x ^ (-1 - (1 / 4) * n) / (b * x ^ n + c * x ^ (2n))), (:b => 1.13, :c => 2.13, :n => 3.13)),
                      (:((a + b * x) ^ m * (c + d * x) ^ (-4 - m) * (e + f * x)),
                       (:a => 1.13, :b => 2.13, :c => 3.13, :d => 4.13, :e => 5.13, :f => 6.13, :m => 7.13)),
                      (:(atan(a * x) / (c + d * x ^ 2) ^ (7 / 2)), (:a => 1.13, :c => 2.13, :d => 3.13)),
                      (:(atan(a * x) / (c + d * x ^ 2) ^ (9 / 2)), (:a => 1.13, :c => 2.13, :d => 3.0)),
                      (:(atan(a * x) / (c + d * x ^ 2) ^ (7 / 2)), (:a => 0.5, :c => 1.0, :d => 2.0)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        # (the atan integrands without a RootSum; x^(-1 - n/4)/(b xⁿ + c x²ⁿ) has one)
        occursin("atan", string(f)) && @test F isa Expr
        env(x0) = Expr(:block, :(x = $x0), (:($(p.first) = $(complex(p.second))) for p in vals)...)
        ev(e, x0) = Core.eval(Main, Expr(:let, env(x0), e))
        Fv(t) = F isa Risch.IntegralWithRootSums ? complex(F(:x => real(t), vals...)) : ev(F, t)
        for x0 in (0.31, 0.57, 1.7)
            fv = ev(f, complex(x0))
            @test abs((Fv(complex(x0 + 1e-6)) - Fv(complex(x0 - 1e-6))) / 2e-6 - fv) < 1e-5 * max(1, abs(fv))
        end
    end
end

# conjugates of normalized fractions without gcds (conj_frac, conj_frac_rev), the derivative check at two images of the
# parameters (step CK; ℚ(i)(a, …, g) for (d + e x)³ (f + g x) (a + b asin(c x)): > 600 s, now seconds), acosh(u)
# beside radicals of k (u² - 1) in u² - 1, the answer times √R/(√(u - 1) √(u + 1)) (step AH)
@testset "parameter-heavy inverse trig: conjugates, checks at images (step CK), acosh radicals (step AH)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    vals = (:a => 1.13, :b => 2.13, :c => 3.13, :d => 4.13, :e => 5.13, :f => 6.13, :g => 7.13, :h => 8.13)
    env(x0) = Expr(:block, :(x = $x0), (:($(p.first) = $(complex(p.second))) for p in vals)...)
    ev(e, x0) = Core.eval(Main, Expr(:let, env(x0), e))
    dcheck(F, f, x0) = (fv = ev(f, complex(x0));
                        abs((ev(F, complex(x0) + 1e-6) - ev(F, complex(x0) - 1e-6)) / 2e-6 - fv) < 1e-5 * max(1, abs(fv)))
    for f in (:((d + e * x) ^ 3 * (f + g * x) * (a + b * asin(c * x))),
              :(x ^ 2 * (d + e * x ^ 2) ^ 2 * (a + b * asec(c * x))))
        t = @elapsed F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Expr
        @test t < 200
        for x0 in (0.13, 0.29, -0.21)
            @test dcheck(F, f, x0)
        end
    end
    Risch.CONJ_CHECK[] = true                           # (conj_frac, conj_frac_rev compared with frac)
    try
        f = :((d + e * x) * (a + b * asin(c * x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test all(x0 -> dcheck(F, f, x0), (0.13, -0.21))
    finally
        Risch.CONJ_CHECK[] = false
    end
    # step AH: real where c x ≥ 1; s = √R/(√(u - 1) √(u + 1)) is constant on each interval and the inner answer is
    # written in √(u - 1) √(u + 1) (step AB), so every x: 0 < c x < 1 and c x < 0 too (complex values)
    for f in (:((f + g * x) * (d - c ^ 2 * d * x ^ 2) ^ (3 / 2) * (a + b * acosh(c * x))),
              :(((f + g * x) ^ 2 * (a + b * acosh(c * x))) / (d - c ^ 2 * d * x ^ 2) ^ (3 / 2)),
              :((x ^ 4 * (a + b * acosh(c * x))) / (d - c ^ 2 * d * x ^ 2) ^ (5 / 2)),
              :(acosh(x) / sqrt(x ^ 2 - 1)), :(x * acosh(c * x) / sqrt(c ^ 2 * x ^ 2 - 1)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Expr && occursin("sqrt(x + -1) * sqrt(x + 1)", replace(string(F), "c * x" => "x"))
        for x0 in (0.57, 1.7, 0.13, 0.25, -0.13, -0.25, -0.57, -1.7)
            @test dcheck(F, f, x0)
        end
    end
    # no radical proportional to u² - 1: nothing (d + e x² is not)
    @test Risch.acosh_radical_ratio(:((a + b * acosh(c * x)) / (d + e * x ^ 2) ^ (7 / 2)), :x, "x", build, identity) === nothing
end

# SymPy round 14: a radical of log(1/x) (#11876): log(xᵏ) = k log x for x > 0 in step LU's x = eᵘ; a radical of π/x
# (#11891): π and ℯ split out of the radicand like a parameter (step RK), √(π/x) = √π √(1/x)
@testset "SymPy round 14: radicals of log(1/x) and of π/x, quotients written as products" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(π = pi), :(erf = $(Risch.erf))), e))
    for f in (:(sqrt(log(1 / x))), :(sqrt(log(x ^ -1))), :(sqrt(log(1 / x)) * x), :(log(1 / sqrt(x)) ^ (3 / 2)),
              :(sqrt(pi / x)), :(sqrt(pi * x)), :(x * sqrt(pi / x)), :(sqrt(2pi / x ^ 3)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.13, 0.57)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # a quotient written as a product N·D⁻¹ with N a sum, term by term (step LS; SymJ's form of (log(1 + y) - log(1 - y))/(2y),
    # SymPy #10851, #10798): each log(1 ± y)/y gives a dilogarithm
    for f in (:((1 // 2) * x ^ -1 * (-(log(-x + 1)) + log(x + 1))), :(x ^ -1 * (log(x + 1) - log(1 - x))),
              :((log(1 + x) - log(1 - x)) / (2x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("li2", string(F))
        for x0 in (0.13, 0.57)
            @test isapprox((Risch.term_value(F, "x", x0 + 1e-6) - Risch.term_value(F, "x", x0 - 1e-6)) / 2e-6,
                           Risch.term_value(f, "x", x0); rtol = 1e-6)
        end
    end
    # π kept as the constant √π, not a float
    @test occursin("sqrt(pi)", string(Risch.risch_integrate(:(sqrt(pi / x)), :x; build = build, lift = identity)))
end

# SymPy round 15: a polynomial numerator over log x (#9367: SymJ's (x² - 1)·log(x)⁻¹, term by term by step LS);
# a shifted binomial denominator (#8954: (A + x)⁴ - C⁴, step BN in u = x + A instead of a RootSum)
@testset "SymPy round 15: numerators over log x, shifted binomial denominators" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for f in (:((x ^ 2 - 1) * log(x) ^ -1), :((x - 1) * log(x) ^ -1), :((x ^ 2 - 1) / log(x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test occursin("expinti", string(F))
        evr(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(expinti = $(Risch.expinti))), e))
        for x0 in (0.13, 0.57, 1.7)
            @test isapprox((evr(F, x0 + 1e-6) - evr(F, x0 - 1e-6)) / 2e-6, evr(f, x0); rtol = 1e-6)
        end
    end
    for (f, valss) in ((:(1 / ((A + x) ^ 4 - C ^ 4)), ((:A => 1.13, :C => 2.13), (:A => -0.7, :C => 0.4))),
                       (:(x / ((A + x) ^ 3 + C ^ 3)), ((:A => 1.13, :C => 2.13),)),
                       (:(1 / ((A + (B - A) * x / L) ^ 4 - C ^ 4)),
                        ((:A => 1.13, :B => 2.13, :C => 3.13, :L => 4.13), (:A => 2.5, :B => 1.13, :C => 0.7, :L => 1.3))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Expr && !occursin("RootSum", string(F))
        for vals in valss
            env(x0) = Expr(:block, :(x = $x0), (:($(p.first) = $(complex(p.second))) for p in vals)...)
            ev(e, x0) = Core.eval(Main, Expr(:let, env(x0), e))
            for x0 in (0.31, 1.7, -2.9)
                fv = ev(f, complex(x0))
                @test abs((ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6 - fv) < 1e-5 * max(1, abs(fv))
            end
        end
    end
end

# per-call state (SymPy #10450, #10449): the steps' flags and depths are fields of a state made by the outermost
# call, not module-level Refs. Flags left set outside a call (step AP's PARTS, a depth) no longer reach a call, and
# concurrent calls on threads give the serial answers (with 4 threads, 45 of 240 calls differed before: refusals,
# a RischError for a NotElementary, another form of the answer)
@testset "per-call state: flags outside a call, concurrent calls" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ri(f) = try string(Risch.risch_integrate(f, :x; build = build, lift = identity)) catch e; "error " * string(typeof(e)) end
    # (inside one call, RISCH_DEPTH = 2 refuses the first and PARTS = true changes the second's answer)
    f1, f2 = :(sqrt(1 + sin(x)) * sqrt(1 - sin(x))), :(atan(a * x) / (c + d * x ^ 2) ^ (7 / 2))
    w1, w2 = ri(f1), ri(f2)
    @test !startswith(w1, "error") && !startswith(w2, "error")
    @test Risch.in_call_state(() -> (Risch.RISCH_DEPTH[] = 2; ri(f1))) != w1
    @test Risch.in_call_state(() -> (Risch.PARTS[] = true; ri(f2))) != w2
    Risch.PARTS[] = true; Risch.RISCH_DEPTH[] = 2
    try
        @test ri(f1) == w1 && ri(f2) == w2
    finally
        Risch.PARTS[] = false; Risch.RISCH_DEPTH[] = 0
    end
    @test Risch.CALL_STATE[] === nothing
    fs = [:(sqrt(1 + sin(x)) * sqrt(1 - sin(x))), :(x ^ 2 / sqrt(x ^ 6 + x + 1)), :(x ^ 2 * atan(x)), :(1 / (x * sqrt(x ^ 5 + 1))),
          :(atan(a * x) / (c + d * x ^ 2) ^ (7 / 2)), :(sqrt(7 - 2x ^ 2))]
    serial = Dict(string(f) => ri(f) for f in fs)
    res = fetch.([Threads.@spawn (string(f), ri(f)) for f in repeat(fs, 8)])
    @test all(v == serial[k] for (k, v) in res)
end

# step AB: acosh(u)' = u'/(√(u - 1) √(u + 1)) everywhere on the principal branch; the tower's √(u² - 1) is that only
# for Re u ≥ 0, so the answer's radicals of u² - 1 are written √(u - 1) √(u + 1) (∫ acosh x = x acosh x - √(x² - 1)
# was wrong at x = -0.5, -2.1). Checked on both sides of 0 and beyond ±1 (complex values off u ≥ 1)
@testset "acosh answers off its real domain (step AB)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for f in (:(acosh(x)), :(acosh(c * x)), :(x * acosh(c * x)), :(x ^ 2 * acosh(c * x)), :(acosh(a + b * x)), :(x * acosh(x ^ 2)),
              :(acosh(x) ^ 2), :(acosh(c * x) ^ 2), :(acosh(c * x) / x ^ 2))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        f == :(acosh(x)) && @test occursin("sqrt(x + -1) * sqrt(x + 1)", string(F))
        ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $(complex(t))), :(c = $(complex(1.3))), :(a = $(complex(0.4))),
                                                  :(b = $(complex(1.7)))), e))
        for x0 in (2.1, 0.7, 0.3, -0.3, -0.7, -2.1)
            fv = ev(f, x0)
            @test abs((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6 - fv) < 1e-4 * max(1, abs(fv))
        end
    end
end

# step XL off the real domain of atanh, acoth: exp(n atanh u) = (1 + u)ⁿ (1 - u²)^(-n/2) σⁿ, σ = sign(1 - u), and
# exp(n acoth u) with v = 1/u, σ = sign(1 + v), for every real u (principal values; without σ the answers were wrong
# for u > 1, atanh, and -1 < u < 0, acoth). Evaluated node by node in 256 bits with zero imaginary parts made +0 (as
# the scan's check: sqrt(-t - 0im) takes the other branch); points where the answer has asin of an argument > 1 are
# left out (∫ 1/√(1 - x²) = asin x fails there too: asin's convention off [-1, 1], Rubi's answers alike)
@testset "step XL: exponentials of atanh, acoth on every interval" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    function evb(ex, vals)
        z = ex isa Symbol ? (haskey(vals, ex) ? vals[ex] : Core.eval(Main, ex)) : ex isa Number ? ex :
            (ex isa Expr && ex.head === :call) ?
                (ex.args[1] isa Symbol ? Core.eval(Main, ex.args[1]) : ex.args[1])(map(a -> evb(a, vals), ex.args[2:end])...) :
            Core.eval(Main, ex)
        w = Complex{BigFloat}(z)
        iszero(imag(w)) ? Complex(real(w), big(0.0)) : w
    end
    setprecision(BigFloat, 256) do
        for f in (:(exp(atanh(a * x)) * x), :(exp(2 * atanh(a * x)) / x ^ 2), :(exp(acoth(a * x)) * x ^ 2),
                  :(exp(atanh(a * x)) * sqrt(1 - a ^ 2 * x ^ 2)), :(exp(3 * atanh(a * x)) * x ^ 2), :(exp(-atanh(a * x)) / (1 - a ^ 2 * x ^ 2)),
                  :(exp(-3 * acoth(a * x)) * x), :(exp(atanh(a * x)) + exp(2 * atanh(a * x))),
                  :(x * exp(acoth(a * x)) + exp(acoth(a * x)) ^ 2), :(exp(atanh(a * x) / 2)),
                  :(x / exp(atanh(a * x))), :((1 - a ^ 2 * x ^ 2) / exp(3 * acoth(a * x))))   # (σ out of a denominator)
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            at(t) = Dict{Symbol,Any}(:x => Complex{BigFloat}(t), :a => Complex{BigFloat}(big"1.13"))
            h = big"1e-30"
            for x0 in big.((0.31, 0.62, 1.7, 3.1, -0.31, -0.62, -1.7, -3.1))
                (occursin("asin", string(F)) && 1.13 * x0 > 1) && continue
                fv = evb(f, at(x0))
                @test abs((evb(F, at(x0 + h)) - evb(F, at(x0 - h))) / 2h - fv) <= big"1e-20" * max(1, abs(fv))
            end
        end
    end
end

# exponentials of atanh, acoth beside radicals with parameters (Rubi 7.3.6, 7.4.2): step XL's integrand tried again with
# step RK's split when refused for a radicand (c^(3/2) (1 - 1/(a x))^(3/2), below the outermost call); step AL's y = a x
# with a rational radicand through the tower (c - c/(a x) ↦ c - c/y); √(c s²) with s rational by its branches (step SQ:
# (1 - y²)²/y² after step NR's i, √(1 - y²) √(1 - 1/y²)). Checked on every interval (|a x| < 1, |a x| > 1, x < 0) as
# the step XL testset above does (256 bits, zero imaginary parts made +0; asin of an argument > 1 left out)
@testset "exponentials of atanh, acoth with radicals of parameters (steps XL, RK, AL, SQ)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    function evb(ex, vals)
        z = ex isa Symbol ? (haskey(vals, ex) ? vals[ex] : Core.eval(Main, ex)) : ex isa Number ? ex :
            (ex isa Expr && ex.head === :call) ?
                (ex.args[1] isa Symbol ? Core.eval(Main, ex.args[1]) : ex.args[1])(map(a -> evb(a, vals), ex.args[2:end])...) :
            Core.eval(Main, ex)
        w = Complex{BigFloat}(z)
        iszero(imag(w)) ? Complex(real(w), big(0.0)) : w
    end
    setprecision(BigFloat, 256) do
        for f in (:((c - c / (a * x)) ^ (9 / 2) / exp(atanh(a * x))), :(exp(atanh(a * x)) * (c - c / (a ^ 2 * x ^ 2)) ^ (7 / 2)),
                  :(exp(3 * atanh(a * x)) * x * sqrt(c - c / (a ^ 2 * x ^ 2))), :(exp(acoth(a * x)) * (c - c / (a * x)) ^ (3 / 2)),
                  :(sqrt(c - c / (a * x)) / (exp(acoth(a * x)) * x)), :(exp(acoth(a * x)) / (c - a ^ 2 * c * x ^ 2) ^ (5 / 2)),
                  :((c - a ^ 2 * c * x ^ 2) ^ (3 / 2) / exp(acoth(a * x))), :(sqrt(1 - x ^ 2) * sqrt(1 - 1 / x ^ 2)),
                  # (and √(a + a sec) √(c - c sec): the merged radicand a c (1 - sec²) = -a c tan², a constant times a
                  # square, Rubi 4.5.2.1)
                  :(sec(e + f * x) * (a + a * sec(e + f * x)) ^ (3 / 2) * sqrt(c - c * sec(e + f * x))))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            @test F isa Expr
            at(t) = Dict{Symbol,Any}(:x => Complex{BigFloat}(t), :a => Complex{BigFloat}(big"1.13"), :c => Complex{BigFloat}(big"2.13"),
                                     :e => Complex{BigFloat}(big"0.4"), :f => Complex{BigFloat}(big"1.3"))
            h = big"1e-30"
            for x0 in big.((0.31, 0.62, 1.7, 3.1, -0.31, -0.62, -1.7, -3.1))
                (occursin("asin", string(F)) && 1.13 * x0 > 1) && continue
                fv = evb(f, at(x0))
                @test abs((evb(F, at(x0 + h)) - evb(F, at(x0 - h))) / 2h - fv) <= big"1e-20" * max(1, abs(fv))
            end
        end
    end
end

# SymPy round 17: principal powers of odd powers (#6251: (x³)^(1/3) = ζ x, ζ locally constant, step RP on every
# interval); a parameter radicand of either discriminant sign (#7147: step PR's answer written with the integrand's own
# radical); step PW's sign factor on the radical summands only (#7154: acos(1 - x/5) + √(10x - x²)); the radical of a
# reciprocal (#7109); log of a root (#6382, a hang); Ei by parts (#7000); x² sech²x (#6875, step XP)
@testset "SymPy round 17: branches of odd powers, radicand signs, sign factors, Ei and sech² by parts" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    # (exact rationals for p//q, integer powers by multiplication: a complex exponent 3 gave (x³) an imaginary part of
    # either sign, and the cube root the other branch)
    function evb(ex, vals)
        if ex isa Expr && ex.head === :call && ex.args[1] === :// && all(a -> a isa Integer, ex.args[2:end])
            return Complex{BigFloat}(ex.args[2] // ex.args[3])
        end
        if ex isa Expr && ex.head === :call && ex.args[1] === :^
            e = ex.args[3]
            r = e isa Integer ? e : (e isa Expr && e.head === :call && e.args[1] === :- && length(e.args) == 2 && e.args[2] isa Integer) ? -e.args[2] : nothing
            r === nothing || return (b = evb(ex.args[2], vals); w = r >= 0 ? b^r : inv(b^(-r)); iszero(imag(w)) ? Complex(real(w), big(0.0)) : w)
        end
        z = ex isa Symbol ? (haskey(vals, ex) ? vals[ex] : Core.eval(Main, ex)) : ex isa Number ? ex :
            (ex isa Expr && ex.head === :call) ?
                (ex.args[1] isa Symbol ? Core.eval(Main, ex.args[1]) : ex.args[1])(map(a -> evb(a, vals), ex.args[2:end])...) :
            Core.eval(Main, ex)
        w = Complex{BigFloat}(z)
        iszero(imag(w)) ? Complex(real(w), big(0.0)) : w
    end
    setprecision(BigFloat, 256) do
        h = big"1e-30"
        dok(f, F, at, x0) = (fv = evb(f, at(x0)); abs((evb(F, at(x0 + h)) - evb(F, at(x0 - h))) / 2h - fv) <= big"1e-20" * max(1, abs(fv)))
        # (x³)^(±1/3) etc. at every x (complex values for x < 0)
        for f in (:((x ^ 3) ^ (-1 // 3)), :((x ^ 3) ^ (1 // 3)), :((x ^ 3) ^ (2 // 3)), :(x + (x ^ 3) ^ (1 // 3)),
                  :(((x + 1) ^ 3) ^ (1 // 3)), :((x ^ 3 / (x - 2) ^ 3) ^ (1 // 3)))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            for x0 in big.((-2.3, -0.7, 0.4, 1.3, 3.1))
                @test dok(f, F, t -> Dict{Symbol,Any}(:x => Complex{BigFloat}(t)), x0)
            end
        end
        @test string(Risch.risch_integrate(:((x ^ 6) ^ (1 // 3)), :x; build = build, lift = identity)) == "1//3 * x ^ 3"
        # x/√(a x² + b x + c)³ for b² > 4ac too
        f = :(x / sqrt(a * x ^ 2 + b * x + c) ^ 3)
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for (a, b, c) in ((2, 5, 1), (1, 0, -1), (1, 1, 1), (-1, 1, 3))
            at(t) = Dict{Symbol,Any}(:x => Complex{BigFloat}(t), :a => Complex{BigFloat}(a), :b => Complex{BigFloat}(b), :c => Complex{BigFloat}(c))
            for x0 in big.((-3.1, -1.3, -0.2, 0.4, 1.7, 2.9))
                a * x0 ^ 2 + b * x0 + c > 0 || continue
                @test dok(f, F, at, x0)
            end
        end
        # sums with an acos and a radical; √(1 - cos²x) beside x
        for (f, xs) in ((:(acos(1 - x / 5) + sqrt(10x - x ^ 2)), (0.6, 3.0, 7.0, 9.4)), (:(acos(x / 5) + sqrt(25 - x ^ 2)), (-4.0, 0.6, 3.0)),
                        (:(x + sqrt(1 - cos(x) ^ 2)), (0.6, 2.0, 4.0, 5.5)), (:(x * sin(x) + sqrt(1 - cos(x) ^ 2) * sin(x)), (0.6, 4.0)))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            for x0 in big.(xs)
                @test dok(f, F, t -> Dict{Symbol,Any}(:x => Complex{BigFloat}(t)), x0)
            end
        end
        F = Risch.risch_integrate(:(acos(1 - x / 5) + sqrt(10x - x ^ 2)), :x; build = build, lift = identity)
        at1(t) = Dict{Symbol,Any}(:x => Complex{BigFloat}(t))
        # ∫₀¹⁰ = 35π/2 (the answer's limits at the ends, where the radical vanishes)
        @test abs(real(evb(F, at1(10 - big"1e-60")) - evb(F, at1(big"1e-60"))) - 35 * big(pi) / 2) < 1e-12
        # √(a²/(a² - x²)) and other radicals of κ/V
        for (f, vals, xs) in ((:(sqrt(a ^ 2 / (a ^ 2 - x ^ 2))), (2, 0.7, -2), (-0.5, 0.1, 0.6)),
                              (:(x / sqrt(a / (a + x ^ 2))), (2,), (-1.5, 0.4)))
            F = Risch.risch_integrate(f, :x; build = build, lift = identity)
            for a in vals, x0 in big.(xs)
                at2(t) = Dict{Symbol,Any}(:x => Complex{BigFloat}(t), :a => Complex{BigFloat}(a))
                @test dok(f, F, at2, x0)
            end
        end
    end
    # log of a root: ½ log u first (the Clausen integrand in seconds, not minutes; by parts, step AP, with step PX's Li₂
    # in complex form, the constant e^i printed as such)
    t0 = time()
    let g = :(log(sqrt((cos(1) - cos(x)) ^ 2 + (sin(1) - sin(x)) ^ 2))),
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test occursin("polylog", string(F))
        function evq(e, x0)                         # (zero imaginary parts as +0)
            go(t) = begin
                z = t === :x ? complex(x0) : t isa Number ? t :
                    (t isa Expr && t.head === :call) ? (t.args[1] === :polylog ? Risch.polylog : Core.eval(Main, t.args[1]))(map(go, t.args[2:end])...) :
                    Core.eval(Main, t)
                w = ComplexF64(z)
                iszero(imag(w)) ? complex(real(w), 0.0) : w
            end
            go(e)
        end
        for x0 in (0.3, 2.1, -0.6)
            @test isapprox(real((evq(F, x0 + 1e-6) - evq(F, x0 - 1e-6)) / 2e-6), real(evq(g, x0)); rtol = 1e-5)
        end
    end
    @test time() - t0 < 60
    @test occursin("clausen2", string(Risch.risch_integrate(:(log(sqrt(1 - cos(x)))), :x; build = build, lift = identity)))
    # Ei by parts
    evr(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(expinti = $(Risch.expinti))), e))
    @test string(Risch.risch_integrate(:(expinti(log(x))), :x; build = build, lift = identity)) == "x * expinti(log(x)) + -1 * expinti(2 * log(x))"
    for f in (:(expinti(log(x))), :(x * expinti(log(x))), :(expinti(x) / x ^ 2), :(log(x) * expinti(x)))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (0.4, 1.7, 3.1)
            @test isapprox((evr(F, x0 + 1e-6) - evr(F, x0 - 1e-6)) / 2e-6, evr(f, x0); rtol = 1e-5)
        end
    end
    # x² sech²x, x tanh x: by parts twice (step XP with the hyperbolic functions as exponentials)
    for f in (:(x ^ 2 / cosh(x) ^ 2), :(x * tanh(x)), :(x ^ 2 / (exp(x) + 1)), :(x * sinh(x) / cosh(x) ^ 3))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        for x0 in (-1.3, 0.4, 1.7, 3.1)
            @test isapprox(real((Risch.term_value(F, "x", x0 + 1e-6) - Risch.term_value(F, "x", x0 - 1e-6)) / 2e-6),
                           real(Risch.term_value(f, "x", x0)); rtol = 1e-5)
        end
    end
end

# SymPy round 18: exp of log x (#4890: x = eᵘ, a Gaussian in u, step LU), exp of polynomials in 1/x (#5376: u = 1/x,
# step UR), Gaussians with a symbolic coefficient (#5547: z = u/√c, step GS), ∫ A·F(u) for the exponential, error and
# trigonometric integrals: by parts (Si, Ci, Shi, Chi as Ei, step EB) or not elementary when ∫ A is not rational
# (#5326, #5741: Liouville, step SN), constants of unknown functions as opaque constants (digamma(1))
@testset "SymPy round 18: erf of log and 1/x, symbolic Gaussians, special-function integrands" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    SF = SpecialFunctions
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $x0), :(z = $x0), :(y = $x0), :(a = 0.7 + 0im), :(L = 1.9 + 0im),
                                                 :(erf = $(SF.erf)), :(erfi = $(SF.erfi)), :(expinti = $(SF.expinti)),
                                                 :(sinint = $(SF.sinint)), :(cosint = $(SF.cosint))), e))
    dok(F, f, v, x0) = (fv = ev(f, x0); abs((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6 - fv) < 1e-6 * max(1, abs(fv)))
    for (f, v, xs) in ((:(exp(-log(x) ^ 2)), :x, (0.3, 1.7, 4.1)), (:(x ^ a * exp(-log(x) ^ 2)), :x, (0.3, 1.7)),
                       (:(x ^ 2 * exp(log(x) ^ 2)), :x, (0.3, 1.7)),
                       (:(exp(1 / x ^ 2)), :x, (-1.3, 0.6, 1.7)), (:(exp(-1 / x ^ 2)), :x, (-1.3, 0.6)), (:(x ^ 2 * exp(-1 / x ^ 2)), :x, (0.6, 1.7)),
                       (:(cos(a * z ^ 2)), :z, (0.3, 1.1, -0.8)), (:(sin(a * z ^ 2)), :z, (0.3, -0.8)), (:(exp(im * a * z ^ 2)), :z, (0.3, 1.1)),
                       (:(cos(pi * z ^ 2)), :z, (0.3, 1.1)), (:(cos(2 * pi * z ^ 2 / L) ^ 2), :z, (0.3, 1.1)), (:(z ^ 2 * cos(a * z ^ 2)), :z, (0.3, 1.1)))
        F = Risch.risch_integrate(f, v; build = build, lift = identity)
        @test F isa Expr
        for x0 in xs
            @test dok(F, f, v, complex(x0))
        end
    end
    @test occursin("erf", string(Risch.risch_integrate(:(exp(-log(x) ^ 2)), :x; build = build, lift = identity)))
    # by parts: Si, Ci as Ei; Ci(π² z)/z and erf(y)/y not elementary (∫ 1/z = log z is not rational)
    for f in (:(cosint(y)), :(sinint(y)), :(y * cosint(y)), :(sinint(2y)))
        F = Risch.risch_integrate(f, :y; build = build, lift = identity)
        for y0 in (0.4, 1.7, 3.1)
            @test isapprox(real((ev(F, y0 + 1e-6) - ev(F, y0 - 1e-6)) / 2e-6), real(ev(f, y0)); rtol = 1e-6)
        end
    end
    for f in (:(erf(y) / y), :(cosint(y) / y), :(sinint(y) / y), :(expinti(y) / y), :(erfi(2y) / y), :(erf(y) / (1 + y ^ 2)),
              :((-cosint(y * pi ^ 2) + log(pi)) / y - digamma(1) / y + log(y) / y + log(pi) / y))
        @test_throws Risch.NotElementary Risch.risch_integrate(f, :y; build = build, lift = identity)
    end
    @test string(Risch.risch_integrate(:(digamma(1) / z), :z; build = build, lift = identity)) == "digamma(1) * log(z)"
end

# Rubi sample 2306: by parts with asin's 1/√(1 - c²x²) beside Q's √(d f - c² d f x²), two radicals of one radicand
# for the tower until `align_radicals` writes the first with the second (solved by v1.3.0 by another route)
@testset "Step AP: L′'s radical aligned with Q's (sample 2306)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    f = :((a + b * asin(c * x)) / ((d + c * d * x) ^ (5 / 2) * sqrt(f - c * f * x)))
    F = Risch.risch_integrate(f, :x; build = build, lift = identity)
    @test F isa Expr
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 0.3), :(b = 1.7), :(c = 0.8), :(d = 1.2), :(f = 0.9),
                                                :(x = $t)), e))
    for x0 in (-0.9, -0.2, 0.4, 1.1)
        @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
    end
end

# an inverse function of its own function, atanh(tanh(a + b x)) (Rubi 7.3.7): w ↦ ±(a + b x), then a ↦ ±w - b x in the
# answer (step IC; acoth(tanh u) = u + iπ/2 is complex: values checked as complex numbers)
@testset "Step IC: atanh(tanh(a + b x)) and its kin" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 0.37 + 0im), :(b = 1.3 + 0im), :(x = $t)), e))
    w, v = :(atanh(tanh(a + b * x))), :(acoth(tanh(a + b * x)))
    for f in (:(x ^ 3 * $w ^ 3), :(x ^ 2 / sqrt($w)), :(x ^ (7 / 2) / $w ^ 3), :(x ^ 3 / $v ^ 2),
              :(x * atan(tan(a + b * x))), :(x ^ 2 * acot(tan(a + b * x))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.31, 0.77, 1.4)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # (a symbol of L elsewhere in f: not this step)
    @test Risch.integrate_inverse_compositions(:(a * atanh(tanh(a + b * x))), :x; build = build, lift = identity) === nothing
end

# Chebyshev's binomials x^m (a + b xⁿ)^p, m and p fractional, by u = xⁿ: one radical of a linear or Möbius radicand
# in u (step CB; Rubi 1.1.3, (c x)^(1/2)/(a - b x²)^(3/4), x⁸/(a - b x⁴)^(1/4))
@testset "Step CB: x^m (a + b xⁿ)^p by u = xⁿ" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    # (in 256-bit precision: at x = 0.31, f ≈ 8e-5 beside |F| ≈ 2, and the Float64 difference quotient lost 3e-6)
    ev(e, t) = setprecision(BigFloat, 256) do
        Core.eval(Main, Expr(:let, Expr(:block, :(a = big"1.13" + 0im), :(b = big"0.37" + 0im), :(c = big"1.6" + 0im),
                                        :(x = $(big(t)) + 0im)), e))
    end
    for f in (:(x ^ (1 / 2) / (1 - x ^ 2) ^ (3 / 4)), :((c * x) ^ (1 / 2) / (a - b * x ^ 2) ^ (3 / 4)),
              :(x ^ 8 / (a - b * x ^ 4) ^ (1 / 4)), :(1 / ((c * x) ^ (5 / 2) * (a + b * x ^ 2) ^ (5 / 4))))
        F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.31, 0.77, 1.4)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-6)
        end
    end
    # (a bare x beside x²: no u = xⁿ)
    @test Risch.integrate_monomial_power_subst(:(sqrt(x) / (1 + x + x ^ 2) ^ (3 / 4)), :x; build = build, lift = identity) === nothing
end

# two square-root radicands over ℚ(i)(…) whose exponents sum to an integer, as step RM merges them after t = tan:
# √(L₁ L₂) = σ L₁ √(L₂/L₁), one Möbius radicand (step PQ; Rubi 4.3.2.1, 4.3.3.1, √(a + i a tan) tan^(3/2) (A + B tan))
@testset "Step PQ: √((a + i a t)(c + d t)) through the Möbius radicand" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    imsub(e) = e == :(sqrt(-1)) ? im : e isa Expr ? Expr(e.head, map(imsub, e.args)...) : e
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 1.13 + 0im), :(A = 0.6 + 0im), :(B = 1.7 + 0im), :(c = 0.4 + 0im),
                                                :(d = 0.9 + 0im), :(e = 0.3 + 0im), :(f = 1.2 + 0im), :(x = $t + 0im)), imsub(e)))
    I = :(sqrt(-1))
    for g in (:((c + d * tan(e + f * x)) ^ (3 / 2) / (a + $I * a * tan(e + f * x)) ^ (3 / 2)),
              :(sqrt(a + $I * a * tan(c + d * x)) * tan(c + d * x) ^ (3 / 2) * (A + B * tan(c + d * x))),
              :((A + B * tan(c + d * x)) / (tan(c + d * x) ^ (3 / 2) * (a + $I * a * tan(c + d * x)) ^ (5 / 2))))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.21, 0.77, 1.1, -0.5)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(g, x0); rtol = 1e-6)
        end
    end
end

# the imaginary unit beside a radical or a hyperbolic function: step PR's repeated factor x² (d²x² - 2i d) written over
# ℚ(i), and step IP inside step AP's parts for a quadratic radicand (sample 2715, asinh(d x² - i)); sinh, csch, … of L
# as sin, csc, … of i L (step HI: √(a + i a csch(c + d x)) = √(a - a csc(i (c + d x))), sample 2630)
@testset "i beside asinh(d x² - i) and csch (steps PR, IP, HI)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    imsub(e) = e in (:(sqrt(-1)), :I) ? im : e isa Expr ? Expr(e.head, map(imsub, e.args)...) : e
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 1.13 + 0im), :(b = 0.7 + 0im), :(c = 0.4 + 0im), :(d = 0.9 + 0im),
                                                :(x = $t + 0im)), imsub(e)))
    for g in (:(a + b * asinh(-I + d * x ^ 2)), :(asinh(I + d * x ^ 2)), :(sqrt(a + I * a * csch(c + d * x))),
              :(sqrt(a + I * a * sinh(c + d * x))), :((a + sqrt(-1) * a * csch(c + d * x)) ^ (1 / 2)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.21, 0.77, 1.1, -0.5)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(g, x0); rtol = 1e-6)
        end
    end
end

# conjugate linear radicands with i beside an inverse hyperbolic function: step IH's coefficients over ℚ(i), and step
# RM's merge (d + i c d x)^(3/2) (f - i c f x)^(5/2) = σ d f (1 + c²x²)^(3/2) (…) (sample 2700, Rubi 7.1.4)
@testset "conjugate radicands with i beside asinh (steps IH, RM)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    imsub(e) = e in (:(sqrt(-1)), :I) ? im : e isa Expr ? Expr(e.head, map(imsub, e.args)...) : e
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 1.13 + 0im), :(b = 0.7 + 0im), :(c = 0.4 + 0im), :(d = 0.9 + 0im),
                                                :(f = 1.2 + 0im), :(x = $t + 0im)), imsub(e)))
    for g in (:((d + I * c * d * x) ^ (3 / 2) * (f - I * c * f * x) ^ (5 / 2) * (a + b * asinh(c * x)) ^ 2),
              :((d + I * c * d * x) ^ (1 / 2) * (f - I * c * f * x) ^ (1 / 2) * (a + b * asinh(c * x))))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.21, 0.77, 1.1, -0.5)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(g, x0); rtol = 1e-6)
        end
    end
end

# √(a + i a t) (c + d t)^k after t = tan, steps PQ and LC: the rational integral in u = √((c + d t)/(1 + i t)) is even in
# u, and its denominator splits over ℚ(i)(c, d) in w = u²: partial fractions, logs with √((c - i d)/2), √(-i d) (step EB;
# sample 1842, where the real route's RootSum over c, d did not finish)
@testset "Step EB: binomial partial fractions over ℚ(i)(c, d)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    imsub(e) = e in (:(sqrt(-1)), :I) ? im : e isa Expr ? Expr(e.head, map(imsub, e.args)...) : e
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 1.13 + 0im), :(c = 0.4 + 0im), :(d = 0.9 + 0im), :(e = 0.3 + 0im),
                                                :(f = 1.2 + 0im), :(x = $t + 0im)), imsub(e)))
    for g in (:(sqrt(a + I * a * tan(e + f * x)) * (c + d * tan(e + f * x)) ^ (3 / 2)),
              :(sqrt(a + I * a * tan(e + f * x)) * sqrt(c + d * tan(e + f * x))),
              :(sqrt(c + d * tan(e + f * x)) / sqrt(a + I * a * tan(e + f * x))),
              :((a + I * a * tan(e + f * x)) ^ (3 / 2) / sqrt(c + d * tan(e + f * x))))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.21, 0.77, 1.1, -0.5)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(g, x0); rtol = 1e-6)
        end
    end
end

# a RootSum for a denominator of several squarefree factors: each partial fraction alone, where step BN scales
# 2 - x³ to closed form (step SF; sample 1808, cot² (a + i a tan)^(1/3) after u³ = 1 + i tan)
@testset "Step SF: partial fractions by squarefree factors" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    imsub(e) = e in (:(sqrt(-1)), :I) ? im : e isa Expr ? Expr(e.head, map(imsub, e.args)...) : e
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(a = 1.13 + 0im), :(c = 0.4 + 0im), :(d = 0.9 + 0im), :(x = $t + 0im)), imsub(e)))
    for g in (:(3 / ((x ^ 3 - 1) ^ 2 * (2 - x ^ 3))), :(cot(c + d * x) ^ 2 * (a + I * a * tan(c + d * x)) ^ (1 / 3)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.21, 0.77, 1.1, -0.5)
            @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(g, x0); rtol = 1e-6)
        end
    end
end

# a radicand κ/V, κ > 0 rational: (κ/V)^e = κ^e V^(-e) (step KV). ∫ √(16/(1 - x²)) was 8 atan(…/x), right as a derivative
# but with a jump of 8π at x = 0 (SymPy audit, risch-antiderivative-atan-jump-real-line); now 4 asin x
@testset "Step KV: κ/V radicands, no jump on the real line" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $t)), e))
    for (g, a, b, v) in ((:(sqrt(16 / (1 - x ^ 2))), -0.5, 0.5, 4π / 3), (:(sqrt(2 / (1 - x ^ 2))), -0.5, 0.5, sqrt(2) * π / 3),
                         (:(sqrt(4 / (1 + x ^ 2))), -1.0, 1.0, 4 * asinh(1.0)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test isapprox(ev(F, b) - ev(F, a), v; rtol = 1e-10)
        @test isapprox((ev(F, 0.3 + 1e-6) - ev(F, 0.3 - 1e-6)) / 2e-6, ev(g, 0.3); rtol = 1e-6)
    end
    @test Risch.risch_integrate(:(sqrt(16 / (1 - x ^ 2))), :x; build = build, lift = identity) == :(4 * asin(x))
end

# a large root index beside radical-free summands: those integrated apart. x^2.5556 = x^(6389/2500) made the whole sum
# an integral in u = x^(1/2500), x/(x - 3.6⁷⁰) one of degree 2500 that did not finish (SymPy audit,
# risch-float-exponent-ratio-huge-power-r12; x/(x - 5) took 27 s)
@testset "large root index beside radical-free summands" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $t)), e))
    for g in (:(x ^ 9 - x ^ 2.5556 - x / (x - 3.6 ^ 70)), :(x ^ 2.5556 + x / (x - 5)))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 30
        x0, h = complex(big"1.5"), big"1e-30"
        @test isapprox((ev(F, x0 + h) - ev(F, x0 - h)) / (2h), ev(g, x0); rtol = 1e-6)
    end
end

# a parameter expression that vanishes at the default parameter values (b - 1, b² - 1 at b = 1): its sign at the values
# k + 1/2 instead of a zero sign (SymPy audit, risch-radical-with-parameter-unsupported-r12: ∫₀^π of
# b sin t/(2 (1 + (b² - 1) cos²t)^(3/2)) = 1)
@testset "parameter expressions vanishing at the default values (step SO)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t, b) = Core.eval(Main, Expr(:let, Expr(:block, :(t = $t + 0im), :(b = $b + 0im)), e))
    for g in (:(b * sin(t) / (2 * (1 + (b ^ 2 - 1) * cos(t) ^ 2) ^ (3 / 2))), :(sin(t) / (1 + (b - 1) * cos(t) ^ 2) ^ (3 / 2)))
        F = Risch.risch_integrate(g, :t; build = build, lift = identity)
        @test F isa Expr
        for b in (2.0, 3.0), t0 in (0.3, 1.0, 2.0, 2.9)
            @test isapprox((ev(F, t0 + 1e-6, b) - ev(F, t0 - 1e-6, b)) / 2e-6, ev(g, t0, b); rtol = 1e-6)
        end
    end
    g = :(b * sin(t) / (2 * (1 + (b ^ 2 - 1) * cos(t) ^ 2) ^ (3 / 2)))
    F = Risch.risch_integrate(g, :t; build = build, lift = identity)
    @test isapprox(real(ev(F, π - 1e-7, 2.0) - ev(F, 1e-7, 2.0)), 1.0; rtol = 1e-6)
end

# a square under an even root over the parameter field: (r² W²)^e = σ (r W)^(2e), σ locally constant (step RI;
# sample 950, Rubi 1.2.2.2: 1/(a² + 2ab x² + b² x⁴)^(1/4) = σ/√(a + b x²))
@testset "Step RI: a square under a fourth root" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t, a, b) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $t + 0im), :(a = $a + 0im), :(b = $b + 0im)), e))
    for g in (:(1 / (a ^ 2 + 2 * a * b * x ^ 2 + b ^ 2 * x ^ 4) ^ (1 / 4)), :(x ^ 2 / (a ^ 2 + 2 * a * b * x ^ 2 + b ^ 2 * x ^ 4) ^ (3 / 4)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for (a, b) in ((1.3, 0.7), (2.0, -0.5)), x0 in (0.3, 0.9, -0.6, 1.4)
            @test isapprox((ev(F, x0 + 1e-6, a, b) - ev(F, x0 - 1e-6, a, b)) / 2e-6, ev(g, x0, a, b); rtol = 1e-6)
        end
    end
end

# log(1/u) as -log(u) (step LR): ∫ log(1/x)/(1 - x) was li₂(1/x) with log(x - 1), complex on (0, 1); now -li₂(1 - x), real
# there, with ∫₀¹ = π²/6 (SymPy audit, definite-antiderivative-complex-on-interval)
@testset "Step LR: log(1/u) as -log(u)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, a) = real(Risch.term_value(e, "x", a))       # li2 evaluated by PolyLog
    F = Risch.risch_integrate(:(log(1 / x) / (1 - x)), :x; build = build, lift = identity)
    @test !occursin("1 / x", string(F))
    for x0 in (0.2, 0.5, 0.8)
        @test isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, log(1 / x0) / (1 - x0); rtol = 1e-6)
    end
    @test string(Risch.risch_integrate(:(log(1 / x) ^ 2 / x), :x; build = build, lift = identity)) == "1//3 * log(x) ^ 3"
end

# exp(c + a x² + b/x²), a b > 0: completing the squares (√|a| x ∓ √|b|/x)², two erf (erfi) terms (step XR; SymPy audit,
# risch-erf-rational-argument-missing: ∫ e^(-x² - 1/x²) = √π/4 (e⁻² erf(x - 1/x) + e² erf(x + 1/x)))
@testset "Step XR: exp(a x² + b/x²)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $t), :(π = big(pi)), :(erf = $(SpecialFunctions.erf))), e))
    setprecision(256) do
        for g in (:(exp(-x ^ 2 - 1 / x ^ 2)), :(exp(-2 * x ^ 2 - 3 / x ^ 2)), :(exp(-(x ^ 4 + 1) / x ^ 2)))
            F = Risch.risch_integrate(g, :x; build = build, lift = identity)
            @test occursin("erf", string(F))
            h = big"1e-30"
            for x0 in big.((0.4, 0.9, 1.3, -0.7))
                @test isapprox((ev(F, x0 + h) - ev(F, x0 - h)) / (2h), ev(g, x0); rtol = 1e-12)
            end
        end
    end
    F = Risch.risch_integrate(:(5 * exp(1 + x ^ 2 + 1 / x ^ 2)), :x; build = build, lift = identity)
    @test occursin("erfi", string(F))
    for x0 in (0.6, 1.3)
        @test isapprox((Risch.term_value(F, "x", x0 + 1e-6) - Risch.term_value(F, "x", x0 - 1e-6)) / 2e-6,
                       5 * exp(1 + x0 ^ 2 + 1 / x0 ^ 2); rtol = 1e-6)
    end
end

# a radical of c·x^p with p symbolic: (c x^p)^e / x^(p e) is constant for x > 0 (step RS; sample 438, Rubi 1.1.3.2:
# ∫ x^(-1 - n/2) √(b xⁿ) = √(b xⁿ) x^(-n/2) log x)
@testset "Step RS: radicals of c·x^p, p symbolic" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t, n, b) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $t), :(n = $n), :(b = $b)), e))
    for g in (:(x ^ (-1 - (1 / 2) * n) * (b * x ^ n) ^ (1 / 2)), :(x ^ (-1 - (1 / 3) * n) * (b * x ^ n) ^ (1 / 3)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test occursin("log(x)", string(F))
        for x0 in (0.4, 1.3, 2.7), (n, b) in ((3.0, 2.0), (-1.7, 0.6))
            @test isapprox((ev(F, x0 + 1e-6, n, b) - ev(F, x0 - 1e-6, n, b)) / 2e-6, ev(g, x0, n, b); rtol = 1e-6)
        end
    end
end

@testset "Step BR: even quartics over a parameter field, by the roots of the quadratic in x²" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t, ps) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $t), [:($k = $v) for (k, v) in ps]...), e))
    # (Δ = p² - 4q of either sign: the answer is complex in between, its derivative the integrand)
    pss = ((:a => 1.3 + 0im, :b => 0.7 + 0im, :c => 2.1 + 0im, :d => 0.4 + 0im, :e => 1.6 + 0im, :p => 0.8 + 0im, :q => 2.3 + 0im,
            :A => 1.1 + 0im, :B => 2.1 + 0im),
           (:a => -0.9 + 0im, :b => 2.6 + 0im, :c => 1.2 + 0im, :d => 1.5 + 0im, :e => 0.6 + 0im, :p => -3.1 + 0im, :q => 1.1 + 0im,
            :A => -0.4 + 0im, :B => 0.8 + 0im))
    for g in (:(1 / (x ^ 4 + p * x ^ 2 + q)), :((x ^ 3 + x - 1) / (x ^ 4 + p * x ^ 2 + q)),
              :(1 / (x * (x ^ 4 + p * x ^ 2 + q))), :(1 / ((d + e * x) ^ 4 + b * (d + e * x) ^ 2 + a)),
              :(sqrt(d + e * x) / (a + b * x + c * x ^ 2)), :(1 / (sqrt(d + e * x) * (a + b * x + c * x ^ 2))),   # samples 758, 759
              :((x * sqrt(d + e * x)) / (a + b * x + c * x ^ 2)),                                                  # 903
              :((d + e * x ^ 2) ^ 3 / (a + b * x ^ 2 + c * x ^ 4) ^ 2),                                           # 997
              :(x ^ 2 / (a + b * x ^ 2 + c * x ^ 4) ^ 2), :((A + B * x) / ((a + b * x + c * x ^ 2) ^ 2 * sqrt(x))),
              :(cos(x) ^ 4 / (a + b * cos(x) + c * cos(x) ^ 2)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test !occursin("RootSum", string(F))
        for ps in pss, x0 in (0.37, 1.9)
            @test isapprox((ev(F, x0 + 1e-6, ps) - ev(F, x0 - 1e-6, ps)) / 2e-6, ev(g, x0 + 0im, ps); rtol = 1e-5)
        end
    end
end

@testset "Step HB: u = cosh L or sinh L for hyperbolic integrands odd in sinh or cosh" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $t), :(a = 2.3 + 0im), :(b = 0.7 + 0im), :(c = 0.4 + 0im), :(d = 1.3 + 0im)), e))
    for g in (:(sinh(c + d * x) ^ 9 / (a - b * sinh(c + d * x) ^ 4) ^ 2),          # sample 2496 (minutes before)
              :(sinh(x) ^ 5 / (a - b * sinh(x) ^ 4) ^ 2), :(cosh(d * x) ^ 3 / (a + b * sinh(d * x) ^ 2) ^ 2))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test !occursin("exp", string(F))
        for x0 in (0.3, 0.9, 1.6)
            # (step BR's form inside: complex at some parameter values, its derivative the integrand)
            @test isapprox((ev(F, complex(x0 + 1e-6)) - ev(F, complex(x0 - 1e-6))) / 2e-6, ev(g, x0); rtol = 1e-5)
        end
    end
end

@testset "Step BS: Bioche's s = sin u, cos u with parameters and possible real poles" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, t, a, b) = Core.eval(Main, Expr(:let, Expr(:block, :(x = $t), :(a = $a), :(b = $b), :(c = 0.4), :(d = 1.3)), e))
    for g in (:(cos(c + d * x) ^ 5 / (a + b * sin(c + d * x)) ^ 8),           # sample 1338 (minutes before)
              :(cos(x) ^ 5 / (a + b * sin(x)) ^ 3), :(sin(x) ^ 3 / (a + b * cos(x)) ^ 2))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test !occursin("RootSum", string(F))
        # (a pole in the range, |a| < |b|, or none)
        # (in BigFloat: the power 8 answer cancels heavily; points away from the poles)
        for (a, b) in ((0.6, 1.7), (2.9, 0.8)), x0 in (0.3, 1.1)
            a, b, x0, h = big(a), big(b), big(x0), big(10.0)^-20
            @test isapprox((ev(F, x0 + h, a, b) - ev(F, x0 - h, a, b)) / 2h, ev(g, x0, a, b); rtol = 1e-10)
        end
    end
end

# step XL for atan: exp(c i atan u) = ((1 + iu)/(1 - iu))^(c/2), every real u (Rubi 5.3.6, sample 2392-2400)
@testset "Step XL: exp(c i atan u) as a radical" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, a, b) = Core.eval(Main, Expr(:let, Expr(:block, :(I = im), :(sqrt = z -> Base.sqrt(complex(z))),
                                                  :(x = $(complex(x0))), :(a = $a), :(b = $b)), e))
    for f in (:(1 / (exp(3 * I * atan(a * x)) * x ^ 3)), :(exp((1 / 2) * I * atan(a * x)) * x),
              :(1 / (exp((3 / 2) * I * atan(a * x)) * x ^ 5)), :(exp(3 * im * atan(a + b * x)) / x),
              :(exp((3 / 2) * I * atan(a + b * x)) * x ^ 2), :(exp(2im * atan(x)) * x))
        t = @elapsed F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test t < 30
        @test !occursin("atan(a", string(F))
        for (a, b, x0) in ((0.7, 1.3, 0.3), (0.7, 1.3, 1.1), (-1.9, 0.4, -0.8))
            @test isapprox((ev(F, x0 + 1e-6, a, b) - ev(F, x0 - 1e-6, a, b)) / 2e-6, ev(f, x0, a, b); rtol = 1e-5)
        end
    end
    @test Risch.rewrite_exp_logs(:(exp(atan(x)) * x), :x, build, identity) === nothing   # (no factor i: not algebraic)
end

# step HB with u = tanh L or coth L, the other written as 1/u: a radical of a rational function of u (sample 2570, 2588,
# over 120 s before)
@testset "Step HB: u = tanh L or coth L for hyperbolic radicals" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, a, b) = Core.eval(Main, Expr(:let, Expr(:block, :(sqrt = z -> Base.sqrt(complex(z))), :(x = $(complex(x0))),
                                                  :(a = $a), :(b = $b)), e))
    for f in (:(coth(x) ^ 3 / sqrt(a + b * tanh(x) ^ 2)), :(coth(x) * (a + b * coth(x) ^ 2) ^ (3 / 2)),
              :(tanh(2x + 1) / sqrt(a + b * coth(2x + 1) ^ 2)))
        t = @elapsed F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        for (a, b) in ((2.3, 0.7), (0.6, -1.9), (-0.8, 1.7)), x0 in (0.3, 1.1)
            @test isapprox((ev(F, x0 + 1e-6, a, b) - ev(F, x0 - 1e-6, a, b)) / 2e-6, ev(f, x0, a, b); rtol = 1e-5)
        end
    end
end

# step LP: parameters that are only linear coefficients split off before step TS, ∫ (f₀ + A f₁) = ∫ f₀ + A ∫ f₁
# (sample 1688, 1703, 1734: over 120 s through tan(u/2) over ℚ(A, B, C, a, b), seconds by parts)
@testset "Step LP: linear-coefficient parameters split off before step TS" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(sqrt = z -> Base.sqrt(complex(z))), :(x = $(complex(x0))),
                                          :(a = 2.3), :(b = 0.7), :(c = 0.4), :(d = 1.3), :(e = 0.8), :(A = 1.1), :(B = -0.6), :(C = 0.9)), e))
    for f in (:(((A + B * cos(c + d * x) + C * cos(c + d * x) ^ 2) * sec(c + d * x) ^ 2) / (a + b * cos(c + d * x)) ^ 2),   # 1703
              :(((A + C * cos(c + d * x) ^ 2) * sec(c + d * x) ^ 3) / (a + b * cos(c + d * x)) ^ 4),                         # 1688
              :((A + B * cos(d + e * x) + C * sin(d + e * x)) / (a + b * cos(d + e * x)) ^ 4))                               # 1734
        t = @elapsed F = Risch.risch_integrate(f, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test all(x0 -> isapprox((ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6, ev(f, x0); rtol = 1e-5), (0.3, 1.1, -0.7))
    end
    # a part with no elementary integral: none for the whole (A = 0, 1)
    @test_throws Risch.NotElementary Risch.risch_integrate(:((A + B * cos(x)) / (x * (a + b * cos(x)))), :x; build = build, lift = identity)
end

# steps TQ, TQR with t = cot L when the radicals have cot L and no tan L: √(a + b cot + c cot²) a radical of a quadratic
# in t (sample 1946, 1947: over 120 s, a degree-6 RootSum through t = tan L's 1/t)
@testset "Steps TQ, TQR in t = cot L" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, a, b, c) = Core.eval(Main, Expr(:let, Expr(:block, :(sqrt = z -> Base.sqrt(complex(z))), :(log = z -> Base.log(complex(z))),
                                                    :(x = $(complex(big(x0)))), :(a = $(big(a))), :(b = $(big(b))), :(c = $(big(c))),
                                                    :(d = $(big(0.4))), :(e = $(big(1.3)))), e))
    h = big(10.0)^-20
    for g in (:(sqrt(a + b * cot(d + e * x) + c * cot(d + e * x) ^ 2) * tan(d + e * x) ^ 3),           # 1946
              :(tan(d + e * x) ^ 3 / (a + b * cot(d + e * x) + c * cot(d + e * x) ^ 2) ^ (3 / 2)),       # 1947
              :(tan(x) / sqrt(a + b * cot(x))))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        for (a, b, c) in ((2.3, 0.7, 1.1), (1.4, -0.5, 0.8)), x0 in (0.3, 0.9, -0.5)
            @test isapprox((ev(F, x0 + h, a, b, c) - ev(F, x0 - h, a, b, c)) / 2h, ev(g, x0, a, b, c); rtol = 1e-12)
        end
    end
end

# step SR: x only in c xᵏ, so the integrand in y = c^(1/k) x is free of c, for a NotElementary first (sample 2749:
# over 120 s in residues over ℚ(a, b, d); Rubi's answer has Shi and Chi)
@testset "Step SR: a refusal in y = c^(1/k) x" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    for g in (:(1 / (a + b * acosh(1 + d * x ^ 2)) ^ 2),                                                 # 2749
              :(1 / (a + b * acosh(1 + d * x ^ 2))))
        # (now integrated by step SQ, acosh(1 + d x²) by half angles; quickly, not by the residues)
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test occursin("expinti", string(F))                # (Shi and Chi as Ei of ±(a/b + acosh)/2)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
    end
    # (an answer on the same route is unchanged)
    F = Risch.risch_integrate(:(x * acosh(1 + d * x ^ 2)), :x; build = build, lift = identity)
    @test occursin("acosh", string(F))
end

# step SA: √(c₀(1 ± sin L)) = σ c₀ cos L/√(c₀(1 ∓ sin L)), σ = ±1, then u = sin L (cos the same with sin), before
# step HT's tan(L/2) (sample 1402, 1403, 1480: over 120 s; √ of a quartic in tan(L/2))
@testset "Step SA: square roots of a(1 ± sin L) by u = sin L" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, a, c, d) = Core.eval(Main, Expr(:let, Expr(:block, :(sqrt = z -> Base.sqrt(complex(z))), :(x = $(complex(big(x0)))),
                                                    :(a = $(big(a))), :(c = $(big(c))), :(d = $(big(d))), :(e = $(big(0.4))), :(f = $(big(1.3)))), e))
    h = big(10.0)^-20
    for g in (:(sqrt(a + a * sin(e + f * x)) / (sin(e + f * x) * sqrt(c + d * sin(e + f * x)))),          # 1480
              :((a + a * sin(e + f * x)) ^ (1 / 2) / (c + d * sin(e + f * x)) ^ (7 / 2)),                    # 1402
              :((c + d * sin(e + f * x)) ^ (5 / 2) / (a + a * sin(e + f * x)) ^ (1 / 2)),                    # 1403
              :(sqrt(a - a * cos(x)) / (c + d * cos(x)) ^ (3 / 2)))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test !occursin("tan(1//2", string(F))
        # (parameters positive, c > d: the radical steps' answers in u take d > 0)
        for (a, c, d) in ((2.3, 1.7, 0.6), (1.4, 0.8, 0.5)), x0 in (0.3, 1.9, -1.4)
            @test isapprox((ev(F, x0 + h, a, c, d) - ev(F, x0 - h, a, c, d)) / 2h, ev(g, x0, a, c, d); rtol = 1e-12)
        end
    end
end

# the value of the expression e at vals (symbol ↦ number), each operation in Complex{BigFloat} at 256 bits, a zero
# imaginary part made +0 after each (as the mixed-sign checker does): a -0.0 from sin(x + 0im) at cos x < 0 takes the
# other side of a principal branch cut, and an answer right on the real line looked wrong there
function evb_pz(e, vals)
    setprecision(BigFloat, 256) do
        function go(t)
            z = t isa Symbol ? (haskey(vals, t) ? Complex{BigFloat}(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? Core.eval(Main, t.args[1])(map(go, t.args[2:end])...) : Core.eval(Main, t)
            z isa Number || return z
            w = Complex{BigFloat}(z)
            iszero(imag(w)) ? Complex(real(w), big(0.0)) : w
        end
        go(e)
    end
end

# step SS: (A + B sec L)^e as (A cos L + B)^e cos L^(-e), the radicals' Σ e an integer, then step SA (sample 2039:
# over 120 s through tan(L/2), resultants over ℚ(a, c, d))
@testset "Step SS: radicals linear in sec L or csc L by step SA" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    ev(e, x0, a, c, d) = evb_pz(e, Dict(:x => x0, :a => a, :c => c, :d => d, :e => 0.4, :f => 1.3))
    h = big"1e-30"
    # (every sign pattern: c < 0 had derivative -f through step PR's asin, before its atan form)
    P = ((2.3, 1.7, 0.6), (1.4, 0.8, 0.5), (-1.4, 0.8, -0.5), (-1.4, 0.8, 0.5), (1.4, -0.8, 0.5), (-1.4, -0.8, -0.5))
    for g in (:(sqrt(a + a * sec(e + f * x)) / (c + d * sec(e + f * x)) ^ (1 / 2)),             # 2039
              :(sqrt(a + a * sec(x)) * sqrt(c + d * sec(x))),
              :((a + a * sec(x)) ^ (3 / 2) / sqrt(c + d * sec(x))),
              :(sqrt(a - a * csc(x)) / sqrt(c + d * csc(x))))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test !occursin("tan(1//2", string(F))
        # (where the integrand is real)
        for (a, c, d) in P, x0 in (0.3, 1.9, -1.4, 2.8, -2.6)
            v = ev(g, x0, a, c, d)
            abs(imag(v)) > 1e-30 && continue
            @test abs((ev(F, x0 + h, a, c, d) - ev(F, x0 - h, a, c, d)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
    end
end

# step PR, κ not a square of the parameter field and its sign not proven: asin v (1 - v² = R(u)) as atan(v/√(1 - v²)),
# √(1 - v²) = √u₀/√κ, whose derivative is f for every sign of κ (asin(x/√(d/c)) for ∫ 1/√(d - c x²) had derivative -f
# at c, d < 0, x < 0, across asin's cut)
@testset "Step PR: atan for asin when the sign of κ is not proven" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    P = ((1.4, 0.8, 0.5), (-1.4, 0.8, -0.5), (-1.4, 0.8, 0.5), (1.4, -0.8, 0.5), (-1.4, -0.8, -0.5), (1.4, 0.8, -0.5))
    for g in (:(1 / sqrt(d - c * x ^ 2)), :(1 / sqrt(d + c * x - c * x ^ 2)), :(1 / (sqrt(1 - x) * sqrt(c * x + d))),
              :(1 / (sqrt(a - a * x) * sqrt(c * x + d))), :(sqrt(1 - x) / sqrt(c * x + d)), :(sqrt(d - c * x ^ 2)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test !occursin("asin", string(F))
        n = 0
        for (a, c, d) in P, x0 in (0.3, -0.5, 0.55, 0.9, -0.9, 1.5, 3.0)
            ev(e, t) = evb_pz(e, Dict(:x => t, :a => a, :c => c, :d => d))
            v = ev(g, big(x0))
            abs(imag(v)) > 1e-30 && continue
            n += 1
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
        @test n >= 15
    end
    # (κ > 0 proven, a rational: asin stays)
    @test occursin("asin", string(Risch.risch_integrate(:(1 / sqrt(3 - c ^ 2 * x ^ 2)), :x; build = build, lift = identity)))
end

# step XA: x^(r + L) = x^r x^L, so that x^(-7n) and xⁿ are powers of one generator (samples 548, 549); step XK: a
# symbolic power (e x)^s = K x^s, K = (e x)^s/x^s constant on intervals (samples 2030, 2626); step XK keeps an
# elementary answer only (K R with a RootSum R is evaluated as Re(K R), wrong for K not real: sample 555)
@testset "Steps XA, XK: symbolic powers of x" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    P = ((1.4, 0.8, 0.5, 0.7, 2.3), (-1.4, -0.8, -0.5, -0.7, 2.3), (1.4, -0.8, 0.5, -0.7, -2.3), (-1.4, 0.8, -0.5, 0.7, -1.7))
    for g in (:(x ^ (-1 - 7n) * (a + b * x ^ n) ^ 8), :(x ^ (-1 - 14n) * (a + b * x ^ n) ^ 8),
              :(x ^ (-1 - 2n) * (a + b * x ^ n)), :((e * x) ^ (-1 + n) * (a + b * csch(c + d * x ^ n))),
              :((e * x) ^ (-1 + n) / (a + b * sec(c + d * x ^ n)) ^ 2), :((e * x) ^ (n - 1) * sinh(c + d * x ^ n)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for (a, b, c, d, e) in P, n in (0.37, -1.3), x0 in (0.3, 1.7, -0.6)
            ev(t, y) = evb_pz(t, Dict(:x => y, :a => a, :b => b, :c => c, :d => d, :e => e, :n => n))
            v = ev(g, big(x0))
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
    end
    # (a RootSum beside K: refused, as before)
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:((c * x) ^ (-1 - (2 / 3) * n) / (a + b * x ^ n)), :x;
                                                                 build = build, lift = identity)
    # (without the constant factor, step XA alone, a RootSum answer)
    @test Risch.risch_integrate(:(x ^ (-1 - (2 / 3) * n) / (a + b * x ^ n)), :x; build = build, lift = identity) isa
          Risch.IntegralWithRootSums
end

# step RX: a radicand Σ cᵢ x^(sᵢ) with symbolic sᵢ, a rational power of x taken out (√(a/x² + b xⁿ) = K √(a + b x^(n + 2))/x,
# sample 655); step GU: u = x/√R for an even quartic R, √R/(a - c x⁴) dx = du/((1 - b u²)² - 4 a c u⁴) (sample 1036)
@testset "Steps RX, GU: radicands with symbolic powers; Goursat's u = x/√R" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    P = ((1.4, 0.8, 0.5, 0.7), (-1.4, -0.8, -0.5, 0.7), (1.4, -0.8, 0.5, -0.7), (-1.4, 0.8, -0.5, -0.7), (1.4, 2.9, 0.5, 1.1))
    for g in (:(sqrt(a / x ^ 2 + b * x ^ n)), :(sqrt(a + b * x ^ 2 + c * x ^ 4) / (a * d - c * d * x ^ 4)),
              :(sqrt(1 + b * x ^ 2 + x ^ 4) / (1 - x ^ 4)), :((a + c * x ^ 4) / ((a - c * x ^ 4) * sqrt(a + b * x ^ 2 + c * x ^ 4))))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        m = 0
        for (a, b, c, d) in P, n in (0.37, 1.6), x0 in (0.3, 0.9, 1.7, -0.6, -1.3)
            ev(t, y) = evb_pz(t, Dict(:x => y, :a => a, :b => b, :c => c, :d => d, :n => n))
            v = ev(g, big(x0))
            abs(imag(v)) > 1e-30 && continue
            m += 1
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
        @test m >= 15
    end
    @test string(Risch.risch_integrate(:((a - c * x ^ 4) / (a + b * x ^ 2 + c * x ^ 4) ^ (3 // 2)), :x; build = build,
                                       lift = identity)) == "x / sqrt(a + b * x ^ 2 + c * x ^ 4)"
    # (elliptic: refused, as before)
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:(1 / sqrt(a + b * x ^ 2 + c * x ^ 4)), :x; build = build,
                                                                 lift = identity)
end

# step XK in every occurrence: (c xⁿ)^(1/n) = κ x, also inside a sum (sample 573); step QS: 1/(a + b x + c x²) over
# the parameters split over its roots, one integral ∫ h/(x - ρ) for a symbol ρ (sample 905)
@testset "Steps XK (every occurrence), QS: (c xⁿ)^(1/n) in a sum; 1/Q split over its roots" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    base = (1.4, 0.8, 0.5, 0.7, 1.1, 0.9, 0.6)
    sg = ((1, 1, 1, 1, 1, 1, 1), (-1, -1, -1, -1, -1, -1, -1), (1, -1, 1, -1, 1, -1, 1), (-1, 1, -1, 1, -1, 1, -1),
          (1, 1, -1, 1, 1, 1, 1))
    for g in (:((c * x ^ n) ^ (1 / n) * (a + b * (c * x ^ n) ^ (1 / n))),                         # 573
              :((c * x ^ n) ^ (3 / n) * (a + b * (c * x ^ n) ^ (-1 / n))),
              :(sqrt(f + g * x) / ((d + e * x) ^ (3 / 2) * (a + c * x ^ 2))),                    # 905
              :(x / ((a + c * x ^ 2) * sqrt(d + e * x))),
              :(sqrt(d + e * x) / (a + b * x + c * x ^ 2)),
              :((d + e * x) ^ (1 / 3) / (a + c * x ^ 2)))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        m = 0
        for s in sg, n in (0.37, 1.6), x0 in (0.3, 0.9, 1.7, -0.6, -1.3)
            v7 = s .* base
            ev(t, y) = evb_pz(t, Dict(:x => y, :n => n, (k => v for (k, v) in zip((:a, :b, :c, :d, :e, :f, :g), v7))...))
            v = ev(g, big(x0))
            abs(imag(v)) > 1e-30 && continue
            m += 1
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
        @test m >= 15
    end
    # (a radical of the power itself: refused, as before)
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:(sqrt((c * x ^ n) ^ (1 / n)) * (a + b * (c * x ^ n) ^ (1 / n))),
                                                                 :x; build = build, lift = identity)
end

@testset "Step RP: partial fractions of the rational factor of a radical integrand" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    vals = Dict(:a => 2.3, :b => 0.7, :c => 1.1, :d => 0.4, :e => 1.3, :f => 0.9, :g => 0.6)
    ev(ex, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(sqrt = z -> Base.sqrt(complex(z))), :(log = z -> Base.log(complex(z))),
                                           :(x = $(complex(big(x0)))), [:($k = $(big(v))) for (k, v) in vals]...), ex))
    h = big(10.0)^-20
    for g in (:(sqrt(a + b * x + c * x ^ 2) / ((d + e * x) * (f + g * x) ^ 3)),          # 917
              :(sqrt(a + b * x + c * x ^ 2) / ((d + e * x) * (f + g * x))),
              :((d + e * x) / ((f + g * x) ^ 2 * (a + x) * sqrt(b + c * x))))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test !(F isa Risch.IntegralWithRootSums)
        for x0 in (0.3, 1.9, -0.2)
            @test isapprox((ev(F, x0 + h) - ev(F, x0 - h)) / 2h, ev(g, x0); rtol = 1e-12)
        end
    end
end

# step EP: the conic Hermite reduction over the parameter field before step PR's x = s u when s = √(d/e) would be
# an opaque root: ∫ (d + e x²)^(-7/2) = x P(x²)/(…)·√(d + e x²) over ℚ(d, e), and by parts (a + b acosh(c x))/(d + e x²)^(7/2)
# (sample 2737: refused after 35 s)
# step PR's s = √r with r/κ a square: s = β √κ, not an independent √r (sample 1124: a false NotElementary, e s and √a
# unrelated in the tower)
@testset "Step PR: s through the radical's own √κ" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    cb(v) = complex(big(v))
    vals = Dict(:a => 2.3, :d => 0.7, :e => 1.1, :f => 0.9, :n => 0.6)
    ev(ex, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(sqrt = z -> Base.sqrt(complex(z))), :(log = z -> Base.log(complex(z))),
                                           :(x = $(cb(x0))), [:($k = $(cb(v))) for (k, v) in vals]...), ex))
    h = big(10.0)^-20
    for g in (:((e * x + sqrt(e ^ 2 * x ^ 2 + a)) ^ n / sqrt(e ^ 2 * x ^ 2 + a)),
              :((d + e * x + f * sqrt(a + (2 * d * e * x) / f ^ 2 + (e ^ 2 * x ^ 2) / f ^ 2)) ^ n /
                (a + (2 * d * e * x) / f ^ 2 + (e ^ 2 * x ^ 2) / f ^ 2) ^ (1 / 2)))                     # 1124
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        for x0 in (0.3, -1.2, 2.5)
            @test isapprox((ev(F, x0 + h) - ev(F, x0 - h)) / 2h, ev(g, x0); rtol = 1e-12)
        end
    end
end

@testset "Step EP: conic Hermite reduction over a parameter field" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big(10.0)^-20
    for (g, vs) in ((:((d + e * x ^ 2) ^ (-7 / 2)), ((1.3, 0.7, 0.0), (1.3, -0.7, 0.0), (-1.3, 0.7, 0.0))),
                    (:(x ^ 2 / (d + e * x ^ 2) ^ (3 / 2)), ((1.3, 0.7, 0.0), (-1.3, 0.7, 0.0))),
                    (:((a + b * acosh(c * x)) / (d + e * x ^ 2) ^ (7 / 2)), ((1.3, 0.7, 1.1), (1.3, -0.2, 1.1), (1.3, 0.7, -1.1))))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        # (the algebraic part over ℚ(d, e); ∫ 1/√(d + e x²), left from x²/(d + e x²)^(3/2), keeps its √(d/e))
        occursin("acosh", string(g)) || occursin("x ^ 2 /", string(g)) || @test !occursin("sqrt", replace(string(F), "sqrt(d + e * x ^ 2)" => ""))
        for (d, e, c) in vs, x0 in (1.4, 1.9, 2.6, -1.4, -2.6)
            ev(ex, x0) = Core.eval(Main, Expr(:let, Expr(:block, :(sqrt = z -> Base.sqrt(complex(z))), :(log = z -> Base.log(complex(z))),
                                                  :(acosh = z -> Base.acosh(complex(z))), :(atanh = z -> Base.atanh(complex(z))),
                                                  :(x = $(complex(big(x0)))), :(a = $(big(0.6))), :(b = $(big(1.7))),
                                                  :(c = $(big(c))), :(d = $(big(d))), :(e = $(big(e)))), ex))
            # (where the radicals are real: d + e x² > 0, and c x > 1 for acosh's √(c x - 1) √(c x + 1))
            real(ev(:(d + e * x ^ 2), x0)) > 0 || continue
            occursin("acosh", string(g)) && c * x0 <= 1 && continue
            @test isapprox((ev(F, x0 + h) - ev(F, x0 - h)) / 2h, ev(g, x0); rtol = 1e-12)
        end
    end
    # (g √a as N/a^(k - 1/2), the power of the radicand written once, not (c + d x²)⁴ expanded beside √(c + d x²): by
    # parts, ∫ atan(a x)/(c + d x²)^(9/2) took 31 s through step US's fallbacks; u = x² for the remainder, a x R(x²)/…)
    F = Risch.risch_integrate(:((c + d * x ^ 2) ^ (-9 / 2)), :x; build = build, lift = identity)
    @test !occursin("sqrt", string(F)) && length(string(F)) < 200
    t = @elapsed F = Risch.risch_integrate(:(atan(a * x) / (c + d * x ^ 2) ^ (9 / 2)), :x; build = build, lift = identity)
    @test t < 20
    @test length(string(F)) < 2000
end

# step LF: ∫ of the coefficient of θⁿ with c log w, log w already a level below θ, is in the field, not a new
# logarithm (was a false NotElementary); step LK: A + B log(e ((a + b x)/(c + d x))ⁿ) = K + B n log(…) with K a
# symbol, and the x-free content of each factor outside the integral, on "more than N transcendental constants"
# (samples 640, 1231-1233)
@testset "Steps LF, LK: logs already in the tower; A + B log(e Wⁿ) as one constant" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    for g in (:((log(x) - log(x + 1)) ^ 2 / (x ^ 2 * (x + 1) ^ 2)),
              :((2 + log(x) - log(x + 1)) ^ 3 / (x ^ 3 * (x + 1))))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for x0 in (0.3, 0.9, 1.7, 4.2)
            ev(t, y) = evb_pz(t, Dict(:x => y))
            v = ev(g, big(x0))
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
    end
    base = (1.4, 0.8, 0.5, 0.7, 1.1, 0.9, 0.6, 1.3, 0.75, 1.2)
    sg = ((1, 1, 1, 1, 1, 1, 1, 1, 1, 1), (1, -1, 1, -1, 1, -1, 1, -1, 1, -1), (1, 1, -1, 1, 1, 1, 1, -1, 1, 1))
    for g in (:((A + B * log(e * ((a + b * x) / (c + d * x)) ^ n)) ^ 2 / ((a * g + b * g * x) ^ 3 * (c * i + d * i * x) ^ 2)),
              :((a * g + b * g * x) ^ m * (c * i + d * i * x) ^ (-2 - m) * (A + B * log(e * ((a + b * x) / (c + d * x)) ^ n)) ^ 2))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        m = 0
        for s in sg, x0 in (0.3, 0.9, 1.7, -0.6, -1.3), n in (0.37, 1.6)
            vs = s .* base
            ev(t, y) = evb_pz(t, Dict(:x => y, :n => n, :m => 0.45,
                                      (k => v for (k, v) in zip((:a, :b, :c, :d, :e, :g, :i, :A, :B), vs))...))
            v = ev(g, big(x0))
            abs(imag(v)) > 1e-30 && continue
            m += 1
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
        @test m >= 10
    end
end

# step TZ: sin, cos of a + b log(c xⁿ) with b n = ±i r as powers of x, √(-q²) = σ i q split over σ = ±1; step SE: a
# parameter under a square root as s² (the field then knows (√e)² = e). Both after step HZ found a hidden zero
# (samples 2228, 2230, 2232, 2843)
@testset "Steps TZ, SE: hidden zeros from opaque square roots" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    for g in (:(sin(a + log(c * x ^ n) * sqrt((-1 / 4) / n ^ 2)) ^ 2),
              :(sin(a + log(c * x ^ n) * sqrt(-1 / (4 * n ^ 2))) ^ 2),
              :(sin(a + log(x) * sqrt(-1 / 4)) ^ 2),                      # (n = 1: a radical of a negative rational)
              :(x ^ 2 * sin(a + log(c * x ^ n) * sqrt(-1 / n ^ 2)) ^ 3),
              :(cos(a + log(c * x ^ n) * sqrt((-1 / 9) / n ^ 2)) ^ 3))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for a in (0.7, -1.2), c in (1.3, 0.4), n in (2.5, -1.5, 0.6), x0 in (0.3, 1.1, 2.7)
            ev(t, y) = evb_pz(t, Dict(:x => y, :a => a, :c => c, :n => n))
            v = ev(g, big(x0))
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
    end
    g = :(x ^ 6 * atanh((x * sqrt(e)) / sqrt(d + e * x ^ 2)))
    F = Risch.risch_integrate(g, :x; build = build, lift = identity)
    @test F isa Expr
    m = 0
    for d in (1.3, -0.8), e in (0.7, -2.1), x0 in (0.3, -0.5, 1.4, -2.2)
        ev(t, y) = evb_pz(t, Dict(:x => y, :d => d, :e => e))
        d + e * x0 ^ 2 > 0 || continue
        v = ev(g, big(x0))
        isfinite(real(v)) || continue
        m += 1
        @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
    end
    @test m >= 8
end

@testset "Step TN: w = p + q tan L for a symbolic power" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    # (samples 1839, 1882: refused in t = tan L, the log of a + i a t having no real form)
    for g in (:((a + sqrt(-1) * a * tan(e + f * x)) ^ m * (c - sqrt(-1) * c * tan(e + f * x)) ^ 2),
              :((a + sqrt(-1) * a * tan(e + f * x)) ^ 2 * (A + B * tan(e + f * x)) * (c - sqrt(-1) * c * tan(e + f * x)) ^ n))
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        for p in (Dict(:a => 1.3, :c => 0.7, :e => 0.2, :f => 1.1, :m => 1.7, :n => -0.6, :A => 0.9, :B => -1.4),
                  Dict(:a => -0.8, :c => -1.2, :e => -0.5, :f => -0.7, :m => -2.3, :n => 2.5, :A => -1.1, :B => 0.6)),
            x0 in (0.15, -0.35, 0.55)
            ev(t, y) = evb_pz(t, merge(Dict{Symbol,Any}(:x => y), p))
            v = ev(g, big(x0))
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
    end
end

@testset "Steps SP (inverse trig), EN, NE: singletons of the stratified sample" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    Ei(z) = Risch.expinti(z)
    # (step SP on a radical refused beside asec, acsc: samples 2429, 2439; step EN: Ei(n, z) = Eₙ(z), sample 2945;
    # step NE: u = d + e x + f √R with f² c = e², sample 1122)
    cases = [(:(x * (d + e * x ^ 2) ^ (3 / 2) * (a + b * asec(c * x))), Dict(:a => 1.3, :b => 0.7, :c => 1.1, :d => 0.9, :e => 1.2), (1.4, 2.3)),
             (:(x ^ 5 * (a + b * acsc(c * x)) * sqrt(d + e * x ^ 2)), Dict(:a => -0.6, :b => 1.4, :c => 0.8, :d => 1.7, :e => 0.5), (1.6, 2.9)),
             (:(Ei(-1, a + b * x)), Dict(:a => 0.4, :b => 1.3), (0.3, 1.2)),
             (:(x ^ 2 * Ei(-2, b * x)), Dict(:b => 0.9), (0.4, 1.7)),
             (:(x * Ei(2, b * x)), Dict(:b => 1.3), (0.3, 1.1)),
             (:(x ^ 2 * Ei(3, a + b * x)), Dict(:a => 0.5, :b => 0.8), (0.2, 1.5)),
             (:(sqrt(d + e * x + f * sqrt(a + b * x + (e ^ 2 * x ^ 2) / f ^ 2))), Dict(:a => 1.1, :b => 0.6, :d => 0.9, :e => 1.3, :f => 0.7), (0.4, 1.8)),
             (:(1 / (d + e * x + f * sqrt(a + b * x + (e ^ 2 * x ^ 2) / f ^ 2)) ^ (3 / 2)), Dict(:a => 1.1, :b => 0.6, :d => 0.9, :e => 1.3, :f => 0.7), (0.4, 1.8))]
    # the integrands' Ei(n, z) by its integral (n = -1, -2, 2, 3 at real z > 0), Eₙ(z) = ∫₁^∞ e^(-z t)/tⁿ dt
    En(n, z) = n <= 0 ? exp(-z) * sum(factorial(-n) / factorial(j) * z ^ (j + n - 1) for j in 0:-n) :
               (E = -Ei(-z); for m in 1:n-1; E = (exp(-z) - z * E) / m; end; E)
    for (g, p, xs) in cases
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        gv = Risch.subst_symbols(g, Dict(:Ei => :En))
        hasei = occursin("Ei", string(g))
        for x0 in xs
            # (complex values for the radical answers, their intermediate radicands negative; Ei at real z > 0)
            ev(t, y) = hasei ? Core.eval(@__MODULE__, Expr(:let, Expr(:block, :(x = $y), (:($k = $(big(v))) for (k, v) in p)...,
                                                                    :(Ei = $Ei), :(expinti = $Ei), :(En = $En)), t)) :
                       evb_pz(t, merge(Dict{Symbol,Any}(:x => y), p))
            v = ev(gv, big(x0))
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
    end
end

@testset "Steps LV, QS: residues over too many parameters" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    h = big"1e-30"
    # (u = c + d x leaves a, b, e: step LV, sample 565; Q = d + e x + f x² and d - f x² over their roots with a
    # quadratic radicand: step QS, samples 927 and 930)
    cases = [(:(1 / ((c * e + d * e * x) ^ 3 * (a + b * (c + d * x) ^ 3))),
              [Dict(:a => 1.3, :b => 0.7, :c => 0.4, :d => 1.1, :e => 0.9), Dict(:a => -2.1, :b => 0.6, :c => -0.3, :d => 0.8, :e => -1.2)]),
             (:(1 / ((a + b * x + c * x ^ 2) ^ (3 / 2) * (d + e * x + f * x ^ 2))),
              [Dict(:a => 2.0, :b => 0.5, :c => 1.3, :d => 1.1, :e => -0.4, :f => 0.9), Dict(:a => 1.5, :b => -0.7, :c => 0.8, :d => -1.2, :e => 0.3, :f => 2.1)]),
             (:((a + b * x + c * x ^ 2) ^ (3 / 2) / (x ^ 2 * (d - f * x ^ 2))),
              [Dict(:a => 2.0, :b => 0.5, :c => 1.3, :d => 1.1, :f => 0.6), Dict(:a => 1.5, :b => -0.7, :c => 0.8, :d => -1.2, :f => 2.1)])]
    for (g, ps) in cases
        F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test F isa Expr
        m = 0
        for p in ps, x0 in (0.35, -0.55, 1.45, -2.25)
            ev(t, y) = evb_pz(t, merge(Dict{Symbol,Any}(:x => y), p))
            v = ev(g, big(x0))
            isfinite(real(v)) || continue
            m += 1
            @test abs((ev(F, big(x0) + h) - ev(F, big(x0) - h)) / 2h - v) <= big"1e-20" * max(1, abs(v))
        end
        @test m >= 6
    end
end

# step PX: residues polynomial in x over e^(η x), Li_{j+1}(θ/r) terms in complex form (Rubi's form; samples 1350–2265,
# 2452–2651: trig and hyperbolic functions of a linear argument times a polynomial)
@testset "Step PX: P(x)·R(e^(ηx)) by polylogarithms" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    Main.eval(:(const polylog = $(Risch.polylog)))
    # in ComplexF64, a zero imaginary part made +0 after each operation (as evb_pz)
    function ev(e, vals)
        go(t) = begin
            z = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? Core.eval(Main, t.args[1])(map(go, t.args[2:end])...) : Core.eval(Main, t)
            z isa Number || return z
            w = ComplexF64(z)
            iszero(imag(w)) ? complex(real(w), 0.0) : w
        end
        go(e)
    end
    h = 1e-5
    P = (Dict(:a => 2.3, :b => 0.7, :c => 0.4, :d => 1.3, :e => 0.6, :f => 0.9),
         Dict(:a => -1.7, :b => 0.6, :c => -0.5, :d => 0.8, :e => -0.3, :f => 1.4))
    for g in (:(x / (a + b * sin(x))), :(x / (2 + sin(x))), :(x * tan(2x + 1)), :(x ^ 2 * sech(x)), :(x ^ 2 * sech(a + b * x)),
              :(x ^ 2 * exp(x) / (a + b * exp(2x))), :(x / (3 + cosh(x))), :((c + d * x) ^ 2 / (a + b * tanh(e + f * x))),
              :((e + f * x) / (a + b * cos(c + d * x)) ^ 2), :((c + d * x) ^ 2 * sec(a + b * x) ^ 2),
              :(x / (a + b * sin(x) ^ 2)), :(x / (a + b * cos(x) ^ 2 + c * sin(x) ^ 2)),        # θ⁴ + p θ² + s
              :(x / ((1 + exp(2x)) * (a + b * exp(x) + exp(2x)))),                            # two quadratics (step ST)
              :(x ^ 2 * cosh(x) / (1 + im * sinh(x))))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        # (macOS CI ran 3–4× slower than a local run, and once 183 s for one of these, 2026-12-08: the slowest, (c + d x)²/
        # (a + b tanh(e + f x)), takes about 20 s locally)
        @test t < 400
        @test occursin("polylog", string(F)) || occursin("log", string(F))
        for vals in P, x0 in (0.3, 1.1, -0.8)
            v = ev(g, merge(vals, Dict(:x => x0)))
            d = (ev(F, merge(vals, Dict(:x => x0 + h))) - ev(F, merge(vals, Dict(:x => x0 - h)))) / 2h
            @test abs(d - v) <= 1e-6 * max(1, abs(v))
        end
    end
    # real forms where step CL gives them
    @test occursin("clausen2", string(Risch.risch_integrate(:(x * tan(x)), :x; build = build, lift = identity)))
    @test Risch.polylog(2, 0.5) ≈ π^2 / 12 - log(2)^2 / 2
    @test Risch.polylog(3, 0.5 + 0.2im) ≈ Risch.PolyLog.li(3, 0.5 + 0.2im)
end

# step LG: Σ sₖ(x) logᵏ(α x + β) with poles other than v = 0: Li_{l+2}(v/K) in complex form (samples 1193–1288)
@testset "Step LG: powers of a logarithm by polylogarithms" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    # in ComplexF64, a zero imaginary part made +0 after each operation (log(1 - z), Li_n(z) on one side of the cut)
    function ev(e, vals)
        go(t) = begin
            z = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? (t.args[1] === :polylog ? Risch.polylog : Core.eval(Main, t.args[1]))(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
            z isa Number || return z
            w = ComplexF64(z)
            iszero(imag(w)) ? complex(real(w), 0.0) : w
        end
        go(e)
    end
    h = 1e-6
    P = (Dict(:a => 2.3, :b => 0.7, :c => 0.4, :d => 1.3, :e => 0.6, :n => 2.0),
         Dict(:a => -1.7, :b => 0.6, :c => 1.5, :d => -0.8, :e => 0.9, :n => 3.0))
    for g in (:(log(x) ^ 2 / (d + e * x)), :((a + b * log(c * x)) ^ 2 / (d + e * x)), :(log(x) ^ 2 * x / (d + e * x) ^ 2),
              :(log(2x + 3) ^ 2 / (x ^ 2 + x + 1)), :(log(x + 1) ^ 2 / x), :(x ^ 3 * (a + b * log(c * x ^ n)) ^ 2 / (d + e * x) ^ 2),
              :(log(c * (a + b * x) ^ n) / (d + e * x ^ 2)))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test occursin("polylog", string(F))
        for vals in P, x0 in (0.3, 1.1, 2.4)
            v = ev(g, merge(vals, Dict(:x => x0)))
            (isfinite(v) && abs(imag(v)) < 1e-12) || continue
            d = (ev(F, merge(vals, Dict(:x => x0 + h))) - ev(F, merge(vals, Dict(:x => x0 - h)))) / 2h
            @test abs(d - v) <= 1e-5 * max(1, abs(v))
        end
    end
    # real forms where another step gives them
    @test occursin("repolylog", string(Risch.risch_integrate(:(log(x) ^ 2 / (x + 1)), :x; build = build, lift = identity)))
end

# step HT: atanh(u), acoth(u) by u = tanh t, coth t, then step PX (samples 2752–2783, 2859)
@testset "Step HT: powers of atanh, acoth by u = tanh t" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    function ev(e, vals)                                # (zero imaginary parts as +0)
        go(t) = begin
            z = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? (t.args[1] === :polylog ? Risch.polylog : Core.eval(Main, t.args[1]))(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
            z isa Number || return z
            w = ComplexF64(z)
            iszero(imag(w)) ? complex(real(w), 0.0) : w
        end
        go(e)
    end
    h = 1e-6
    P = (Dict(:a => 0.8, :b => 0.7, :c => 0.6, :d => 1.3, :e => 0.6),)
    for g in (:((d + e * x) ^ 2 * (a + b * atanh(c * x)) ^ 3), :(atanh(c * x) ^ 2 / (x * (1 - c ^ 2 * x ^ 2))),
              :(x ^ 3 * atanh(a + b * x) ^ 2), :(x ^ 4 * acoth(c * x) ^ 3),
              :((a + b * atanh(c / x)) ^ 3 / x ^ 3))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180          # (the first integrand compiles; a slow CI runner took 73 s)
        for vals in P, x0 in (0.3, 0.55, -0.4, 2.1)
            v = ev(g, merge(vals, Dict(:x => x0)))
            (isfinite(v) && abs(imag(v)) < 1e-12) || continue
            d = (ev(F, merge(vals, Dict(:x => x0 + h))) - ev(F, merge(vals, Dict(:x => x0 - h)))) / 2h
            @test abs(d - v) <= 1e-5 * max(1, abs(v))
        end
    end
end

# step LG through w = (a + b x)/(c + d x), the argument of the logarithm; Uⁿ/Vⁿ there as (U/V)ⁿ (samples 1216–1235)
@testset "Step LG: logarithms of a Möbius map" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    function ev(e, vals)                                # (zero imaginary parts as +0)
        go(t) = begin
            z = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? (t.args[1] === :polylog ? Risch.polylog : Core.eval(Main, t.args[1]))(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
            z isa Number || return z
            w = ComplexF64(z)
            iszero(imag(w)) ? complex(real(w), 0.0) : w
        end
        go(e)
    end
    h = 1e-6
    vals0 = Dict(:a => 1.3, :b => 0.7, :c => 2.1, :d => 0.4, :e => 1.6, :n => 1.5, :A => 0.8, :B => 0.6,
                 :f => 0.9, :g => 1.2, :h => 0.5, :i => 0.7)
    for g in (:((A + B * log(e * ((a + b * x) / (c + d * x)) ^ n)) ^ 2 / (f + g * x) ^ 4),
              :((A + B * log((e * (a + b * x) ^ n) / (c + d * x) ^ n)) ^ 2 / (g + h * x)))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180          # (the first integrand compiles: 55 s cold locally, 100 s on a CI runner)
        for x0 in (0.3, 1.1, 2.4)
            vals = merge(vals0, Dict(:x => x0))
            v = ev(g, vals)
            (isfinite(v) && abs(imag(v)) < 1e-12) || continue
            d = (ev(F, merge(vals0, Dict(:x => x0 + h))) - ev(F, merge(vals0, Dict(:x => x0 - h)))) / 2h
            @test abs(d - v) <= 1e-5 * max(1, abs(v))
        end
    end
end

# step GQ: step GT with symbolic coefficients (Fresnel integrals in erf form; samples 1371, 1571, 1579, 2244, 2246)
@testset "Step GQ: Gaussians and trigonometric quadratics with parameters" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    fns = Dict(:erf => SpecialFunctions.erf, :erfi => SpecialFunctions.erfi)
    function ev(e, vals)
        go(t) = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? get(() -> Core.eval(Main, t.args[1]), fns, t.args[1])(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
        go(e)
    end
    h = 1e-6
    P = (Dict(:a => 0.8, :b => 0.7, :c => 0.6, :d => 1.3, :e => 0.6, :f => 1.4),
         Dict(:a => -0.5, :b => -1.1, :c => 0.9, :d => 0.4, :e => -0.3, :f => 2.2))
    for g in (:(x ^ 2 * cos(a + b * x ^ 2)), :((e + f * x) * sin(b * (c + d * x) ^ 2)),
              :((d + e * x) ^ 2 * cos(a + b * x + c * x ^ 2)), :(x ^ 2 * sin(a + b * x + c * x ^ 2) ^ 2),
              :(f ^ (a + b * x + c * x ^ 2) * cos(d + e * x) ^ 3), :(f ^ (a + b * x + c * x ^ 2) * sin(d + e * x + f * x ^ 2)))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test occursin("erf", string(F))
        for vals in P, x0 in (0.3, -0.8, 1.7)
            v = ev(g, merge(vals, Dict(:x => x0)))
            d = (ev(F, merge(vals, Dict(:x => x0 + h))) - ev(F, merge(vals, Dict(:x => x0 - h)))) / 2h
            @test abs(d - v) <= 1e-5 * max(1, abs(v))
        end
    end
end

# step SQ: w = √(a + b A), A = log, asin, acos, asinh, acosh, atan (samples 1186, 1241, 2289, 2336, 2708, 2721, 2377, 2379); a linear radicand (1351, 1566); step UR with cos (1575); asin(±1 + d x²) (2328, 2329)
@testset "Step SQ: half-integer powers of a + b A by w = √(a + b A)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    fns = Dict(:erf => SpecialFunctions.erf, :erfi => SpecialFunctions.erfi)
    function ev(e, vals)
        go(t) = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? get(() -> Core.eval(Main, t.args[1]), fns, t.args[1])(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
        go(e)
    end
    h = 1e-6
    vals = Dict(:a => 0.8, :b => 0.7, :c => 0.6, :d => 1.3, :e => 0.6, :n => 1.3, :f => 1.1)
    for g in (:(x ^ 2 / (a + b * asin(c * x)) ^ (3 / 2)), :(1 / sqrt(acos(a * x))), :(x ^ 3 * sqrt(log(a * x ^ n))),
              :((a + b * log(c * (d + e * x) ^ n)) ^ (1 / 2)), :(x / acosh(a * x) ^ (3 / 2)),
              :((c * e + d * e * x) ^ 2 * sqrt(a + b * asinh(c + d * x))),
              :(sqrt(atan(a * x)) / (c + a ^ 2 * c * x ^ 2) ^ 2), :(x ^ 2 / ((c + a ^ 2 * c * x ^ 2) ^ 2 * atan(a * x) ^ (5 / 2))),
              :((d * x) ^ (3 / 2) * sin(f * x)), :(cos(a + b * x) ^ 3 / (c + d * x) ^ (5 / 2)), :(cos(a + b / x ^ 2) / x ^ 4),
              :((a + b * asin(1 - d * x ^ 2)) ^ (3 / 2)), :((a + b * asin(-1 + d * x ^ 2)) ^ (1 / 2)))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test occursin("erf", string(F))
        n = 0
        for x0 in (0.3, 0.55, -0.4, 1.7, 2.1, 3.0)
            v = ev(g, merge(vals, Dict(:x => x0)))
            (isfinite(v) && abs(imag(v)) < 1e-12) || continue
            d = (ev(F, merge(vals, Dict(:x => x0 + h))) - ev(F, merge(vals, Dict(:x => x0 - h)))) / 2h
            @test abs(d - v) <= 1e-5 * max(1, abs(v))
            n += 1
        end
        @test n >= 2
    end
end

# step EF: erf, erfi, erfc, FresnelS, FresnelC of one argument as inputs: derivative-divides, by parts (samples
# 2926–2929, 2932, 2935, 2936, 2939, 2940)
@testset "Step EF: erf, erfc, FresnelS, FresnelC in the integrand" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    fns = Dict(:erf => SpecialFunctions.erf, :erfi => SpecialFunctions.erfi, :erfc => SpecialFunctions.erfc,
               :FresnelS => z -> (1 + im) / 4 * (SpecialFunctions.erf((1 + im) * sqrt(pi) * z / 2) - im * SpecialFunctions.erf((1 - im) * sqrt(pi) * z / 2)),
               :FresnelC => z -> (1 - im) / 4 * (SpecialFunctions.erf((1 + im) * sqrt(pi) * z / 2) + im * SpecialFunctions.erf((1 - im) * sqrt(pi) * z / 2)),
               # (real-only functions at real arguments)
               :Si => z -> SpecialFunctions.sinint(real(z)), :Ci => z -> SpecialFunctions.cosint(real(z)),
               :sinint => z -> SpecialFunctions.sinint(real(z)), :cosint => z -> SpecialFunctions.cosint(real(z)))
    function ev(e, vals)
        go(t) = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? get(() -> Core.eval(Main, t.args[1]), fns, t.args[1])(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
        go(e)
    end
    h = 1e-6
    vals = Dict(:a => 0.8, :b => 0.7, :c => 0.6, :d => 1.3, :e => 0.6, :m => 1.3, :n => 0.9)
    for g in (:(erf(a + b * x) ^ 2), :(exp(c - b ^ 2 * x ^ 2) * erf(b * x) ^ n), :(exp(c - b ^ 2 * x ^ 2) * erfc(b * x)),
              :(exp(c - b ^ 2 * x ^ 2) / erfc(b * x)), :((c + d * x) * FresnelS(a + b * x)),
              :(cos((1 / 2) * b ^ 2 * π * x ^ 2) * FresnelC(b * x)), :(x ^ 6 * FresnelC(b * x) ^ 2),
              :(x ^ 2 * Si(b * x) ^ 2), :(Ci(a + b * x) ^ 2),
              :((e * x) ^ m * erfi(d * (a + b * log(c * x ^ n)))), :(x ^ 2 * erfi(d * (a + b * log(c * x ^ n)))),
              :((e * x) ^ m * FresnelS(d * (a + b * log(c * x ^ n)))))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 120
        for x0 in (0.31, 0.57, 1.7)
            v = ev(g, merge(vals, Dict(:x => x0)))
            d = (ev(F, merge(vals, Dict(:x => x0 + h))) - ev(F, merge(vals, Dict(:x => x0 - h)))) / 2h
            @test abs(d - v) <= 1e-5 * max(1, abs(v))
        end
    end
end

# step EF's by parts refused when Q = ∫ A is itself a special function and u is not a polynomial: the second integral
# (a Fresnel integral times F′(u) u′ with a radical) took every route for 40-585 s before RischNotImplemented, in SymJ's
# double integral of sin(x² + a²) over the unit disc (SymJIntegrate's report; 24 s with v1.5.1, 15 min on main)
@testset "Step EF: an early refusal for a special Q beside a radical u" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    g = :(cos(x ^ 2) * fresnels(sqrt(2) * sqrt(1 - x ^ 2) / sqrt(π)) + fresnelc(sqrt(2) * sqrt(1 - x ^ 2) / sqrt(π)) * sin(x ^ 2))
    try Risch.risch_integrate(g, :x; build = build, lift = identity) catch end      # (compiled)
    t = @elapsed r = try Risch.risch_integrate(g, :x; build = build, lift = identity) catch e; e end
    @test r isa Risch.RischNotImplemented
    @test t < 20                                        # (1.2 s locally, 36 s before)
end

# step SQ with w = A for a negative integer power of a + b A (or A in a denominator): Ei, Shi, Chi, Si, Ci in w
# (samples 1187, 2346, 2681, 2697, 2705, 2719, 2747, 2749)
@testset "Step SQ: negative powers of a + b A (Ei, Shi, Chi, Si, Ci)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    # (real-only functions: at real arguments; complex ones only reach expinti, whose real part is taken)
    re(f) = z -> f(real(z))
    fns = Dict(:expinti => re(SpecialFunctions.expinti), :sinint => re(SpecialFunctions.sinint), :cosint => re(SpecialFunctions.cosint),
               :sinhint => re(Risch.sinhint), :coshint => re(Risch.coshint))
    function ev(e, vals)
        go(t) = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? get(() -> Core.eval(Main, t.args[1]), fns, t.args[1])(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
        go(e)
    end
    h = 1e-6
    vals = Dict(:a => 0.8, :b => 0.7, :c => 0.6, :d => 1.3, :m => 1.3, :n => 0.9)
    for g in (:(x ^ 2 / asinh(a * x) ^ 2), :((x * sqrt(1 + c ^ 2 * x ^ 2)) / (a + b * asinh(c * x))),
              :(1 / (a + b * acosh(c + d * x)) ^ 3), :(x ^ 3 / acosh(a * x) ^ 3), :((d * x) ^ m / (a + b * log(c * x ^ n)) ^ 3),
              :(1 / (a + b * acos(-1 + d * x ^ 2))), :(1 / (a + b * acosh(1 + d * x ^ 2)) ^ 2))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 120
        n = 0
        for x0 in (0.3, 0.55, 1.7, 2.1, 3.0)
            v = ev(g, merge(vals, Dict(:x => x0)))
            (isfinite(v) && abs(imag(v)) < 1e-12) || continue
            d = (ev(F, merge(vals, Dict(:x => x0 + h))) - ev(F, merge(vals, Dict(:x => x0 - h)))) / 2h
            (isfinite(d) && abs(imag(d)) < 1e-6) || continue      # (Ei of a negative argument: its real part)
            @test abs(d - v) <= 1e-5 * max(1, abs(v))
            n += 1
        end
        @test n >= 2
    end
end

# step AN: the arguments of exp, sin, cos, b^u normalized after a NotElementary (a quotient by the root of a linear
# denominator, the constant part of an exponent as a factor, two sines, cosines of linear arguments as a sum), and
# sinh, cosh of a + b log(c xⁿ) beside an exponential in step SQ's w-integrand (samples 1159, 1160, 2250, 2952, 2953, 2955);
# asech, acsch in step SQ, W(c/x) and Rubi's LambertW in step LW
@testset "Step AN: f^(a + b/x), cos((a + b x)/(c + d x)), Ci(c + d x) sin(a + b x)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    # (real-only functions at real arguments; Ci, Chi of a negative y as of |y|, a constant iπ apart)
    re(f) = z -> f(real(z))
    ab(f) = z -> f(abs(real(z)))
    ci, chi, si, shi = ab(SpecialFunctions.cosint), ab(Risch.coshint), re(SpecialFunctions.sinint), re(Risch.sinhint)
    function W(y)                                       # (Lambert's W by Newton)
        w = log1p(y)
        for _ in 1:60
            w -= (w * exp(w) - y) / (exp(w) * (1 + w))
        end
        w
    end
    fns = Dict(:expinti => re(SpecialFunctions.expinti), :sinint => si, :Si => si, :cosint => ci, :Ci => ci,
               :sinhint => shi, :Shi => shi, :coshint => chi, :Chi => chi, :LambertW => W, :lambertw => W)
    function ev(e, vals)
        go(t) = t isa Symbol ? (haskey(vals, t) ? ComplexF64(vals[t]) : Core.eval(Main, t)) : t isa Number ? t :
                (t isa Expr && t.head === :call) ? get(() -> Core.eval(Main, t.args[1]), fns, t.args[1])(map(go, t.args[2:end])...) :
                Core.eval(Main, t)
        go(e)
    end
    h = 1e-6
    vals = Dict(:a => 0.8, :b => 0.7, :c => 0.6, :d => 1.3, :f => 1.6, :n => 0.9)
    for g in (:(f ^ (a + b / x) * x ^ 2), :(f ^ (a + b / x ^ 2) * x ^ 5), :(cos((a + b * x) / (c + d * x))),
              :(exp((a + b * x) / (c + d * x))), :(Shi(d * (a + b * log(c * x ^ n))) / x ^ 2),
              :(x * Chi(d * (a + b * log(c * x ^ n)))), :(Ci(c + d * x) * sin(a + b * x)), :(Ci(x) * sin(b * x)),
              :(Chi(x) * sinh(b * x)), :(sin(a + b * x) * cos(c + d * x) / x),
              # (step SQ with asech, acsch, sample 2908; step LW with Rubi's LambertW and W(c/x), samples 2982, 2990)
              :(1 / (x ^ 4 * (a + b * asech(c * x)) ^ 2)), :(1 / (x ^ 2 * (a + b * acsch(c * x)))),
              :(LambertW(a * x) ^ 3 / x ^ 5), :(LambertW(a / x) / (1 + LambertW(a / x))), :(lambertw(a / x)))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 120
        n = 0
        for x0 in (0.3, 0.55, 1.7, 2.1, 3.0)
            v = ev(g, merge(vals, Dict(:x => x0)))
            (isfinite(v) && abs(imag(v)) < 1e-12) || continue
            d = (ev(F, merge(vals, Dict(:x => x0 + h))) - ev(F, merge(vals, Dict(:x => x0 - h)))) / 2h
            (isfinite(d) && abs(imag(d)) < 1e-6) || continue      # (Ei of a negative argument: its real part)
            @test abs(d - v) <= 1e-5 * max(1, abs(v))
            n += 1
        end
        @test n >= 2
    end
end

# step HS with two linear factors (a + b x)^p (c + d x)^q times a polynomial, a polynomial times xᵐ (α + β xⁿ)^q,
# (c x)^m, conjugate factors (α ± β x beside α² - β² x², step XL's e^(k atanh(a x))), and xᵐ (α + β x)^q with m ≤ -2
# in u = α + β x (₂F₁(-q, -1; 0; z) was -Inf, sample 130)
@testset "Step HS: two linear factors, polynomial factors, conjugate factors" begin
    hyp = Risch.HYP_ANSWERS[]
    Risch.HYP_ANSWERS[] = true                          # (off in this file: the decision tests expect NotElementary)
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    # (k: z = 1 + k x/a > 1.6 for (a + k x)^n/x²; HypergeometricFunctions' _₂F₁(2, n + 1; n + 2; z + 0im) is wrong for
    # 1 < z < 1.5, its value at z - 0im right)
    vals = Dict(:a => 1.13, :b => 0.7, :c => 0.6, :d => 1.3, :e => 0.9, :f => 1.1, :g => 0.8, :m => 0.37, :n => 0.61,
                :p => 0.43, :k => 4.0)
    function ev(t, x0)
        t isa Symbol && return t === :x ? complex(x0) : complex(vals[t])
        t isa Number && return t
        fn = t.args[1] === :_₂F₁ ? Risch._₂F₁ : Core.eval(Main, t.args[1])
        fn((ev(s, x0) for s in t.args[2:end])...)
    end
    for g in (:((a + b * x) ^ (1 + n) / (c + d * x) ^ n), :((a + b * x) ^ (-1 - n) * (c + d * x) ^ n),
              :((a + b * x) ^ m * (e + f * x) / (c + d * x) ^ m), :((a + b * x) ^ m * (c + d * x) ^ n * (e + f * x) ^ 2),
              :(x ^ m * (c + d * x) ^ n), :((a + k * x) ^ n / x ^ 2), :(x * (a + k * x) ^ n / x ^ 3),
              :((d + e * x) * (d ^ 2 - e ^ 2 * x ^ 2) ^ p / x), :((d + e * x) ^ 3 * (d ^ 2 - e ^ 2 * x ^ 2) ^ p / x ^ 2),
              :(x ^ 5 * (d + e * x) * (a + b * x ^ 2) ^ p), :((1 - x ^ 2) * (1 + b * x ^ 4) ^ p), :((g * x) ^ m * (a + b * x ^ 2) ^ p),
              :(exp(atanh(b * x)) * x ^ m), :(x ^ m / exp(2 * atanh(b * x))), :(x ^ 3 * (1 - b ^ 2 * x ^ 2) ^ p / exp(atanh(b * x))),
              :((a + b * x) ^ m / (a ^ 2 - b ^ 2 * x ^ 2) ^ 2), :(x ^ 2 * (d ^ 2 - e ^ 2 * x ^ 2) ^ p / (d + e * x) ^ 4),
              :((g * x) ^ m * (d ^ 2 - e ^ 2 * x ^ 2) ^ p / (d + e * x) ^ 3))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test occursin("_₂F₁", string(F))
        for x0 in (0.2, 0.35, 0.5)
            v = ev(g, x0)
            d = (ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6
            @test abs(d - v) <= 1e-6 * max(1, abs(v))
        end
    end
    Risch.HYP_ANSWERS[] = hyp
end

# step HS for trigonometric factors of one argument as sinᵖ cosʳ monomials: tan, cot, sec, csc, (d sin w)^m with the
# locally constant ratio, sums of monomials expanded, v = cos w when u = sin w gives a degenerate ₂F₁, a symbolic
# coefficient of x in w, and after step TQ's refusal in t = tan w (samples 1303, 1305, 1307, 1388, 1541, 1617, 1745,
# 1746, 1892, 1919, 1952, 2082, 2207)
@testset "Step HS: tan, cot, sec, csc and sums as sinᵖ cosʳ" begin
    hyp = Risch.HYP_ANSWERS[]
    Risch.HYP_ANSWERS[] = true
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    vals = Dict(:a => 1.13, :b => 0.7, :c => 0.6, :d => 1.3, :e => 0.9, :f => 1.1, :m => 0.37, :n => 0.61, :p => 0.43,
                :A => 0.55, :B => 0.45, :C => 0.85)
    trig = Dict(:sec => z -> 1 / cos(z), :csc => z -> 1 / sin(z), :cot => z -> cos(z) / sin(z), :_₂F₁ => Risch._₂F₁)
    function ev(t, x0)
        t isa Symbol && return t === :x ? complex(x0) : complex(vals[t])
        t isa Number && return t
        fn = get(() -> Core.eval(Main, t.args[1]), trig, t.args[1])
        fn((ev(s, x0) for s in t.args[2:end])...)
    end
    for g in (:(sec(e + f * x) ^ 2 / (b * sin(e + f * x)) ^ (1 / 3)), :(sec(a + b * x) ^ 4 * (c * sin(a + b * x)) ^ m),
              :((d * cos(a + b * x)) ^ n * csc(a + b * x) ^ 2), :((d * sin(e + f * x)) ^ m * (a + b * sin(e + f * x)) ^ 2),
              :((b * cos(c + d * x) ^ m) ^ n), :((b * cos(c + d * x)) ^ n * (A + B * cos(c + d * x)) * sec(c + d * x) ^ 2),
              :((a * sin(e + f * x)) ^ m * (b * tan(e + f * x)) ^ n), :(cot(e + f * x) ^ m * tan(e + f * x) ^ n),
              :(cot(e + f * x) ^ 4 * (b * csc(e + f * x)) ^ m), :((b * tan(e + f * x) ^ 4) ^ p),
              :((d * cot(e + f * x)) ^ n * sin(e + f * x) ^ 4), :((d * cot(e + f * x)) ^ n * csc(e + f * x)),
              :(1 / (c * sec(a + b * x)) ^ (4 / 3)), :((b * sec(c + d * x)) ^ n * (A + B * sec(c + d * x) + C * sec(c + d * x) ^ 2)),
              :(cos(c + d * x) ^ m * (a * sin(c + d * x) + b * tan(c + d * x)) ^ 2), :(csc(c + d * x) ^ 3 * (b * cos(c + d * x)) ^ n))
        t = @elapsed F = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test t < 180                                       # (macOS CI runners: 61.6 s once)
        @test occursin("_₂F₁", string(F))
        for x0 in (0.2, 0.35, 0.5)
            v = ev(g, x0)
            d = (ev(F, x0 + 1e-6) - ev(F, x0 - 1e-6)) / 2e-6
            @test abs(d - v) <= 1e-6 * max(1, abs(v))
        end
    end
    Risch.HYP_ANSWERS[] = hyp
end

# `timeout`: a deadline for the whole call, checked at every risch_integrate and in the gcd and resultant loops;
# TimedOut is neither NotElementary nor RischNotImplemented (SymJIntegrate reads NotElementary as a proof), and the
# state of a timed-out call is the call's own (the next call is unaffected)
@testset "timeout: TimedOut, not NotElementary" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    @test TimedOut <: Exception
    @test !(TimedOut <: Risch.NotElementary) && !(TimedOut <: Risch.RischNotImplemented)
    @test occursin("time limit of 1.5 s", sprint(showerror, TimedOut(1.5)))
    @test any(m -> :timeout in Base.kwarg_decl(m), methods(Risch.risch_integrate))
    # a call that would run for minutes (sample 1414; 2132's one gcd ran 55 s past a 2 s limit before the loop checks)
    for g in (:(1 / ((a + b * sin(e + f * x)) ^ (3 / 2) * (c + d * sin(e + f * x)) ^ (5 / 2))),
              :(cos(c + d * x) ^ (3 / 2) * (a + b * sec(c + d * x)) ^ 4 * (A + B * sec(c + d * x) + C * sec(c + d * x) ^ 2)))
        # (the first call compiles its routes, and compilation counts toward the limit and is not interrupted: 21.7 s on
        # CI's macOS runner; without a limit these run past 120 s. The second call, compiled, stops near the limit)
        t = @elapsed r = try Risch.risch_integrate(g, :x; build = build, lift = identity, timeout = 1.0) catch e; e end
        @test r isa TimedOut
        @test t < 120
        t = @elapsed r = try Risch.risch_integrate(g, :x; build = build, lift = identity, timeout = 1.0) catch e; e end
        @test r isa TimedOut
        # (1 s, and one step that is not divided: 3.5 s at most locally, 23.5 s once on CI's shared macOS runner)
        @test t < 60
    end
    # the next call, and a fast call with a limit, answer as before; so does integrate with a limit
    @test string(Risch.risch_integrate(:(x * exp(x)), :x; build = build, lift = identity)) ==
          string(Risch.risch_integrate(:(x * exp(x)), :x; build = build, lift = identity, timeout = 30))
    @test Risch.integrate(:(x * exp(x)), :x; build = build, lift = identity, timeout = 30.0) !== nothing
    @test_throws TimedOut Risch.risch_integrate(:(x * exp(x)), :x; build = build, lift = identity, timeout = 0)
    @test_throws ArgumentError Risch.risch_integrate(:(x * exp(x)), :x; timeout = -1)
    @test_throws ArgumentError Risch.risch_integrate(:(x * exp(x)), :x; timeout = NaN)
    # NotElementary still decided within a limit
    @test_throws Risch.NotElementary Risch.risch_integrate(:(exp(x) / log(x) ^ 2), :x; build = build, lift = identity, timeout = 60)
    # concurrent calls: each task its own deadline
    t1 = Threads.@spawn try Risch.risch_integrate(:(1 / ((a + b * sin(e + f * x)) ^ (3 / 2) * (c + d * sin(e + f * x)) ^ (5 / 2))), :x;
                                                  build = build, lift = identity, timeout = 1.0) catch e; e end
    t2 = Threads.@spawn Risch.risch_integrate(:(x ^ 2 * sin(x)), :x; build = build, lift = identity)
    @test fetch(t1) isa TimedOut
    @test !(fetch(t2) isa Exception)
end

# step PX on the real line: for θ = e^(i k x) and a root |r| < 1, Li(θ/r) crossed its cut [1, ∞) once per period, so
# the answer, right locally, jumped (∫₀^π x sin x/(1 + cos² x) came out -π²/4, SymJIntegrate); there Li(r/θ), whose
# argument stays in the unit disk. Checked: no jump on [0, 4π], and F(b) - F(a) against a Simpson sum of f
@testset "Step PX: continuous on the real line (Li(r/θ) for |r| < 1)" begin
    build(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    polylog(n, z) = Risch.PolyLog.li(Int(real(n)), complex(z))
    cx(t) = t isa Expr ? Expr(t.head, map(cx, t.args)...) : (t isa Real && !(t isa Bool)) ? complex(float(t)) : t
    # (each term compiled once, as a function of x)
    fn(t) = Core.eval(@__MODULE__, :(let polylog = $polylog; x -> $(cx(t)) end))
    ev(h::Function, x0) = Base.invokelatest(h, complex(x0))
    simpson(fn, a, b, n = 4000) = (h = (b - a) / n; h / 3 * (fn(a) + fn(b) + 4 * sum(fn(a + (2k - 1) * h) for k in 1:n÷2) +
                                                                 2 * sum(fn(a + 2k * h) for k in 1:n÷2-1)))
    for g in (:(x * sin(x) / (1 + cos(x) ^ 2)), :(x / (2 + sin(x))), :(x ^ 2 / (2 + sin(x))), :(x / (2 + cos(x) ^ 2)),
              :(x * cos(x) / (1 + sin(x) ^ 2)), :(x / (4 - 3 * sin(x))), :((1 + x) / (2 + sin(2x))))
        Ft = Risch.risch_integrate(g, :x; build = build, lift = identity)
        @test occursin("polylog", string(Ft))
        F, f = fn(Ft), fn(g)
        xs = range(0.01, 4π, length = 4001)
        h = step(xs)
        vs = [ev(F, x) for x in xs]
        @test all(i -> abs(vs[i + 1] - vs[i] - ev(f, xs[i]) * h) < 1e-2, 1:length(xs)-1)
        for (a, b) in ((0.0, π), (0.5, 7.0))
            @test isapprox(ev(F, b) - ev(F, a), simpson(t -> real(ev(f, t)), a, b); rtol = 1e-8)
        end
    end
    F = fn(Risch.risch_integrate(:(x * sin(x) / (1 + cos(x) ^ 2)), :x; build = build, lift = identity))
    @test isapprox(ev(F, π) - ev(F, 0.0), π ^ 2 / 4; rtol = 1e-10)
end

@testset "step PR: the answer in the integrand's own radicand when the sign oracle knows σ's sign; then ±σ for √(σ²)" begin
    # (SymPy #10211 through SymJIntegrate: √(1 + ((x - y)/h)²) needed h > 0 to simplify; and h³ for (h²)^(3/2), h > 0)
    f = :(1 / sqrt((y - x) ^ 2 + h ^ 2) ^ 3)
    Fp = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, sign = p -> 1)
    @test !occursin("sqrt(h ^ 2)", string(Fp)) && occursin("sqrt((y - x) ^ 2 + h ^ 2)", string(Fp))
    F2 = Risch.risch_integrate(:(sqrt(a ^ 2 - x ^ 2)), :x; build = Risch.expr_build, lift = identity, sign = p -> 1)
    @test occursin("sqrt(a ^ 2 - x ^ 2)", string(F2))
    # (σ's sign unknown: the normalized radicand, one asinh form log(√(1 + v²) + v) for every sign of σ, where
    # log(√u₀/√(σ²) + v/σ) split into cases on σ for SymJIntegrate, SymPy #12568)
    F3 = Risch.risch_integrate(:(1 / sqrt(c ^ 2 + (3 - w * s) ^ 2)), :s; build = Risch.expr_build, lift = identity)
    @test occursin("sqrt(1 + ", string(F3)) && !occursin("/ sqrt(c ^ 2) +", string(F3))
end

@testset "square roots of a power with a repeated factor on every interval (step SQ, not step RP)" begin
    # (√(x⁶) as (√(x²))³ sent √(x²) to the Euler substitution t = √(x²) + x, which is 0 where √(x²) = -x: the answer of
    # ∫ √(a x⁶)/(x (1 - x⁴)) was wrong for x < 0; Rubi 1.3.2 #519, 2026-12-11)
    ev(t, xv, av) = Core.eval(@__MODULE__, Expr(:let, Expr(:block, :(x = $xv), :(a = $av)), t))
    for f in (:(1 / (1 - x ^ 4) - sqrt(a * x ^ 6) / (x * (1 - x ^ 4))), :(sqrt(x ^ 6) / (x * (1 - x ^ 4))),
              :(sqrt(x ^ 10) / (1 + x ^ 2)), :(sqrt(x ^ 6) / (1 + x)), :(sqrt(a * x ^ 6) / (1 + x ^ 2)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity)
        for xv in (0.5, -0.5, 2.5, -2.5), av in (1.0, 2.0)
            d = (ev(F, complex(xv + 1e-6), av) - ev(F, complex(xv - 1e-6), av)) / 2e-6
            @test isapprox(d, ev(f, complex(xv), av); rtol = 1e-5, atol = 1e-8)
        end
    end
    @test string(Risch.risch_integrate(:((x ^ 6) ^ (1 / 3)), :x; build = Risch.expr_build, lift = identity)) == "1//3 * x ^ 3"
end
