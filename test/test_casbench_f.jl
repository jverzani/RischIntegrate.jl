import RischIntegrate as Risch
import SymEngine

# exceptions on casbench suite F (Rubi problems with SymJ terms, reported by SymJIntegrate, 2026-12-07). SymJ is not a
# test dependency: the cases that also show with Expr or SymEngine terms, and the term builder's helpers directly.
module CasbenchF
struct DivisionByZero <: Exception end
divide_by_zero(a, b) = throw(DivisionByZero())
end

@testset "casbench F exceptions" begin
    ebuild = (build = Risch.expr_build, lift = identity)
    # §1: sqrt(-1) of numbers is built as a term, not evaluated to a DomainError
    @test Risch.exact_value(sqrt, (-1,)) === nothing
    @test Risch.exact_value(sqrt, (4,)) == 2
    @test Risch.complex_fallback(sqrt, (-1,)) == im
    @test_throws DomainError Risch.complex_fallback(asin, (2,))
    SymEngine.@vars x a b c d
    @test Risch.exact_call(x, sqrt, (-1,)) isa SymEngine.Basic
    # §5: a term type's division by zero is a refusal
    @test_throws Risch.RischNotImplemented Risch.symbolic_call(x, CasbenchF.divide_by_zero, (1, 0))
    # §2: the quadratic in sin x or cos x with three parameters (step QW), its parameters written as the user's terms
    # (^(::Symbol, ::Basic) before; the step directly: the full call spends minutes in earlier routes first)
    for f in (csc(x)/(a + b*sin(x) + c*sin(x)^2), cos(x)^3/(a + b*sin(x) + c*sin(x)^2),
              sin(x)^4/(a + b*cos(x) + c*cos(x)^2))
        F = Risch.integrate_quartic_split(f, x; kernel = :fun)
        @test F isa SymEngine.Basic
    end
    # §4: real log arguments without positivity constraints
    F = Risch.risch_integrate(:(1/(a + a*cosh(c + d*x))^(3//2)), :x; ebuild...)
    @test F isa Expr
    # §6: sec(c + d x)⁵ (a + i a tan(c + d x)): its check skips points near a pole of the answer
    f = :(sec(c + d*x)^5*(a + im*a*tan(c + d*x)))
    F = Risch.risch_integrate(f, :x; ebuild...)
    @test F isa Expr
    @test Risch.numeric_antiderivative(f, F, "x")
    # (a wrong answer is still refused at those points)
    @test !Risch.numeric_antiderivative(f, :($F + x^2), "x")
    # §7: the sign oracle is asked about terms of the integrand's type only
    seen = Set{Any}()
    orc(p) = (push!(seen, typeof(p)); -1)
    SymEngine.@vars e f0
    for g in ((c + d*x)/(a + b*sec(e + f0*x))^2,)
        try
            Risch.risch_integrate(g, x; sign = orc, timeout = 60.0)
        catch err
            err isa Union{Risch.RischNotImplemented,Risch.NotElementary,Risch.TimedOut} || rethrow()
        end
    end
    @test !isempty(seen)
    @test all(T -> T <: SymEngine.Basic, seen)
    # (nor about a step's placeholder: step QW's ϖ, for the roots of a + b sin x + c sin² x, made SymJIntegrate's cases;
    # it is asked about each root's formula, (-b ± √(b² - 4ac))/(2c), instead)
    asked = Any[]
    for f in (:(cos(x)^3/(a + b*sin(x) + c*sin(x)^2)), :(csc(x)/(a + b*sin(x) + c*sin(x)^2)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, sign = p -> (push!(asked, p); nothing))
        @test !occursin("ϖ", string(F))
    end
    @test !any(p -> occursin("ϖ", string(p)), asked)
    @test any(p -> occursin("sqrt", string(p)), asked)
end
