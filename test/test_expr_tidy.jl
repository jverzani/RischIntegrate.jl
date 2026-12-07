import RischIntegrate as Risch

# a real-mode Expr answer tidied once at the outermost call (src/expr_tidy.jl)
@testset "Expr answers tidied" begin
    E(f) = string(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity))
    @test E(:(1 / (x ^ 2 + a))) == "atan(x / sqrt(a)) / sqrt(a)"           # (0 + 2 * (1//2 / sqrt(a)) * atan(…) before)
    @test E(:(atan(x))) == "x * atan(x) - 1//2 * log(1 + x ^ 2)"           # (+ -1//2 * log(…) before)
    @test E(:(exp(-(x ^ 2)))) == "1//2 * sqrt(π) * erf(x)"                 # (sqrt(1) before)
    @test string(@integrate(x * exp(x), x)) == "(-1 + x) * exp(x)"
    # a custom build is left as it builds
    b(op, args...) = Expr(:call, op isa Symbol ? op : nameof(op), args...)
    @test occursin("0 + ", string(Risch.risch_integrate(:(1 / (x ^ 2 + a)), :x; build = b, lift = identity)))

    # the rules, each keeping the value and its exactness
    T = Risch.tidy_expr_answer
    @test T(:(0 + u)) == :u
    @test T(:(2 * ($(1 // 2) / sqrt(a)))) == :(1 / sqrt(a))
    @test T(:(a / sqrt(a))) == :(sqrt(a))
    @test T(:(u + -1 * v)) == :(u - v)
    @test T(:(u + $(-3 // 4) * v)) == :(u - $(3 // 4) * v)
    @test T(:(1 * u * 1)) == :u
    @test T(:(0 * u)) == 0
    @test T(:(sqrt(1) * exp(0) + log(1))) == 1
    @test T(:(u ^ 1)) == :u
    @test T(:(6 / 4)) == 3 // 2
    @test T(:($(2 // 1) * u)) == :(2u)
    # (_₂F₁'s rational parameters stay quotients: HypergeometricFunctions throws for Rational ones near z = 1)
    @test T(Expr(:call, :_₂F₁, Expr(:call, :/, 1, 2), 1, Expr(:call, :/, 3, 2), :z)) == Expr(:call, :_₂F₁, Expr(:call, :/, 1, 2), 1, Expr(:call, :/, 3, 2), :z)
    @test T(:(0.5 * u)) == :(0.5u)                                      # (a Float kept as it is)
    @test T(:(typemax(Int) * 2 * u)) isa Expr                           # (no overflow)
    @test T(Expr(:call, :*, typemax(Int), 2, :u)) == Expr(:call, :*, typemax(Int), 2, :u)
    # values unchanged at a sample point
    for t in (:(0 + 2 * ($(1 // 2) / sqrt(a)) * atan(x / (($(1 // 2) / sqrt(a)) * (2a)))),
              :(((-1 / (1 + a ^ 2)) * exp(a * x)) * cos(x) + ((a / (1 + a ^ 2)) * exp(a * x)) * sin(x)),
              :(1 + -1x + x ^ 2 + -1 * (u / v) + ($(-1 // 2) * w) / z))
        v0(e) = Core.eval(Main, :(let a = 1.3, x = 0.7, u = 2.1, v = 0.4, w = 1.9, z = 2.6; $e end))
        @test v0(T(t)) ≈ v0(t)
    end
end
