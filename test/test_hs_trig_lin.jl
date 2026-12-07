import RischIntegrate as Risch

# step HS: powers of 1 ± sin w, 1 ± cos w beside polynomials in sin, cos (src/hyp_symbolic.jl, try_trig_lin_symbolic)
@testset "Step HS: powers of 1 ± sin w, 1 ± cos w" begin
    old = Risch.HYP_ANSWERS[]
    Risch.HYP_ANSWERS[] = true
    try
        sub(ex, d) = ex isa Symbol ? get(d, ex, ex) : ex isa Expr ? Expr(ex.head, (sub(a, d) for a in ex.args)...) : ex
        # (_₂F₁ as RischIntegrate's: HypergeometricFunctions is not a test dependency)
        evx(ex, v, x0) = Core.eval(Main, sub(ex, merge(v, Dict{Symbol,Any}(:x => complex(x0), :_₂F₁ => Risch._₂F₁))))
        # F′ = f by central differences at real points, two sets of parameter values
        function hok(f, F)
            for vals in (Dict(:a => 1.3, :c => 0.7, :e => 0.2, :f => 1.1, :d => 0.9, :m => 0.4, :n => 0.35,
                              :A => 0.9, :B => 1.7, :C => 0.6),
                         Dict(:a => 0.6, :c => 1.9, :e => -0.4, :f => 0.8, :d => 1.3, :m => 1.45, :n => 2.3,
                              :A => -0.5, :B => 0.8, :C => 1.4))
                v = Dict(k => complex(x) for (k, x) in vals)
                for x0 in (0.31, 0.57, 1.3)
                    h = 1e-6
                    d = (evx(F, v, x0 + h) - evx(F, v, x0 - h)) / 2h
                    isapprox(d, evx(f, v, x0); rtol = 1e-5, atol = 1e-9) || return false
                end
            end
            true
        end
        # (samples of the 2990: part2 373 388, part3 364 375 416, part4 346 375 376)
        for f in (:(((a + a * sin(e + f * x)) ^ m * (A + B * sin(e + f * x))) / (c - c * sin(e + f * x)) ^ 2),
                  :((a + a * cos(c + d * x)) ^ (2 / 3)),
                  :(sec(e + f * x) * (a + a * sin(e + f * x)) ^ m * (A + B * sin(e + f * x))),
                  :((a + a * sin(e + f * x)) ^ m * (A + C * sin(e + f * x) ^ 2)),
                  :((A + B * cos(c + d * x) + C * cos(c + d * x) ^ 2) / (a + a * cos(c + d * x)) ^ (1 / 3)),
                  :(sin(c + d * x) ^ 3 * (a + a * sin(c + d * x)) ^ n),
                  :((a + a * sin(e + f * x)) ^ m * (A + B * sin(e + f * x) + C * sin(e + f * x) ^ 2)),
                  # (exponents summing to an integer: Euler's form of the ₂F₁)
                  :((a + a * sin(e + f * x)) ^ m * (c - c * sin(e + f * x)) ^ (-2 - m) *
                    (A + B * sin(e + f * x) + C * sin(e + f * x) ^ 2)))
            F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity)
            @test hok(f, F)
        end
        # a + b sin w with b ≠ ±a: three linear factors in s (AppellF1), not this route
        @test Risch.try_trig_lin_symbolic(:((a + b * sin(x)) ^ m), :x; build = Risch.expr_build, lift = identity) === nothing
        # integer exponents: other steps
        @test Risch.try_trig_lin_symbolic(:((1 + sin(x)) ^ 2 * cos(x) ^ 2), :x; build = Risch.expr_build, lift = identity) === nothing
        @test Risch.exp_sum_integer(Risch.SymExp(Risch.Q(-3), Any[:m, :(-1 * m)])) == -3
        @test Risch.exp_sum_integer(Risch.SymExp(Risch.Q(-3), Any[:m, :(-1 * n)])) === nothing
    finally
        Risch.HYP_ANSWERS[] = old
    end
end
