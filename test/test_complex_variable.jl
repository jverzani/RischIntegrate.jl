using Test
import RischIntegrate as Risch
import SymEngine

# F′ = f, checked numerically as a holomorphic derivative (complex_check.jl); the answers carry no symbolic derivative
dok(F, f, x) = Risch.complex_answer_ok(f, F, string(x))

@testset "complex written powers and exponential compositions" begin
    cases = (:(sin(x)/sqrt(cos(x)^3)),
             :((1-2*x+x^2)^(1//5)/(1-x)),
             :((a-x)^2*((a-x)^2)^(1//5)/(a-x)^3),
             :(log(exp(cos(x)))), :(log(exp(x))), :(log(exp(a*x))))
    ev(e, z, a) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a)), e))
    for f in cases, verify in (true, false)
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity,
                                  domain = :complex, verify = verify)
        for a in (-2.0, 1.5),
            z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
                  2.0+0.02im, 2.0-0.02im, 0.8+3im, 0.8-3im),
            h in (1e-6, 1e-6im)
            d = (ev(F,z+h,a)-ev(F,z-h,a))/(2h)
            @test isapprox(d, ev(f,z,a); rtol = 2e-4, atol = 2e-5)
        end
    end
    f = :(x*exp(x^2)/(1+x^2))
    for verify in (true, false)
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity,
                                  domain = :complex, verify = verify)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test dok(F, f, :x)
        for z in (0.4+0.3im, 0.4-0.3im, 0.1+2im, -0.1+2im,
                  0.1-2im, -0.1-2im, 1.2+0.01im, 1.2-0.01im),
            h in (1e-6, 1e-6im)
            @test isapprox((F(:x => z+h)-F(:x => z-h))/(2h), ev(f,z,2);
                           rtol = 2e-4, atol = 2e-5)
        end
    end
    P = Risch.risch_integrate(:(a*x*exp(a*x^2)/(b+a*x^2)), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    peval(e, z, a, b) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b)), e))
    for (a, b) in ((-2, 1), (2, -1)), z in (0.4+0.3im, 0.4-0.3im), h in (1e-6, 1e-6im)
        @test isapprox((P(:x => z+h, :a => a, :b => b)-P(:x => z-h, :a => a, :b => b))/(2h),
                       peval(:(a*x*exp(a*x^2)/(b+a*x^2)),z,a,b); rtol = 2e-4, atol = 2e-5)
    end
    @test_throws Risch.NotElementary Risch.risch_integrate(
        :(exp(x^2)/(1+x^2)), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    G = Risch.risch_integrate(:(1/(x^3+x+1)+log(exp(a*x))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    z, h = 0.8+3im, 1e-6im
    @test G isa Risch.ComplexIntegralWithRootSums
    @test isapprox((G(:x => z+h, :a => 2)-G(:x => z-h, :a => 2))/(2h),
                   ev(:(1/(x^3+x+1)+log(exp(a*x))),z,2); rtol = 2e-4, atol = 2e-5)
    # (log(exp(u)) kept, with its locally constant correction x (log(exp(u)) - u); ∫ sin(log x) from real mode)
    @test dok(Risch.risch_integrate(:(log(exp(sin(log(x))))), :x; build = Risch.expr_build, lift = identity,
                                    domain = :complex), :(log(exp(sin(log(x))))), :x)
    SymEngine.@vars x
    for f in (sin(x)/sqrt(cos(x)^3), (1-2*x+x^2)^(1//5)/(1-x),
              log(exp(cos(x))), log(exp(x)), x*exp(x^2)/(1+x^2))
        F = Risch.integrate(f, x; domain = :complex)
        value(e,z) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => z)))
        for z in (0.4+0.3im, -1.3-0.7im, 0.8+3im, 0.8-3im), h in (1e-6, 1e-6im)
            result(w) = F isa Risch.ComplexIntegralWithRootSums ? F(x => w) : value(F,w)
            @test isapprox((result(z+h)-result(z-h))/(2h), value(f,z); rtol = 2e-4, atol = 2e-5)
        end
    end
end

@testset "complex inverse trigonometric compositions" begin
    cases = (:(atan(sqrt(x))), :(atan(sqrt(x))/(sqrt(x)*(1+x))),
             :(atan(sqrt(1+a*x))), :(atan(sqrt(1+a*x))/(sqrt(1+a*x)*(2+a*x))),
             :(x*exp(atan(x))/(1+x^2)^(3//2)), :(exp(atan(x))/(1+x^2)^(3//2)),
             :((2*x+1)*exp(atan(2*x+1))/(1+(2*x+1)^2)^(3//2)),
             :(acot(x)), :(asec(x)), :(acsc(x)),
             :(asec(a*x)), :(acsc(a*x)), :(acot(a*x)),
             :(acot(exp(x))/exp(x)), :(acot(exp(a*x))/exp(a*x)))
    ev(e, z, a) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a)), e))
    for f in cases, verify in (true, false)
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity,
                                  domain = :complex, verify = verify)
        for a in (-2.0, 1.5),
            z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
                  -2+0.02im, -2-0.02im, 2+0.02im, 2-0.02im,
                  0.02+2im, -0.02+2im, 0.3+1.6im, 0.3-1.6im),
            h in (1e-6, 1e-6im)
            d = (ev(F,z+h,a)-ev(F,z-h,a))/(2h)
            @test isapprox(d, ev(f,z,a); rtol = 2e-4, atol = 2e-5)
        end
    end
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    # (and acsc(√x) since 2026-12-08: acsc in real mode's answer, x acsc(√x) + √x √(1 - 1/x))
    for f in (:(atan(sqrt(x^2+1))), :(acsc(sqrt(x))))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    # (x acot(eˣ) since 2026-12-08: real mode's polylogarithm answer, as a ComplexSpecialTerm)
    F = Risch.risch_integrate(:(x*acot(exp(x))), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test F isa Risch.ComplexIntegralWithRootSums && dok(F, :(x*acot(exp(x))), :x)
    # (asec(x)² since 2026-12-11: real mode's Cl₂ parts as holomorphic continuations)
    @test dok(Risch.risch_integrate(:(asec(x)^2), :x; build = Risch.expr_build, lift = identity, domain = :complex),
              :(asec(x)^2), :x)
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(
        :(exp(atan(x))*sqrt(x+2)), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    # (eᵃᵗᵃⁿ⁽ˣ⁾/√(1+x²) since 2026-12-11: real mode's Re/Im ₂F₁ parts as holomorphic continuations; a ₂F₁ answer,
    # so only with HYP_ANSWERS, which the suite turns off)
    hyp = Risch.HYP_ANSWERS[]
    try
        f = :(exp(atan(x))/sqrt(1+x^2))
        Risch.HYP_ANSWERS[] = true
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
        Risch.HYP_ANSWERS[] = false
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(
            f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    finally
        Risch.HYP_ANSWERS[] = hyp
    end
    f = :(1/(x^3+x+1)+acot(exp(a*x))/exp(a*x))
    F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test F isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    z, h = 0.4+0.3im, 1e-6im
    @test isapprox((F(:x => z+h, :a => -2)-F(:x => z-h, :a => -2))/(2h),
                   ev(f,z,-2); rtol = 2e-4, atol = 2e-5)
    G = Risch.risch_integrate(:(1/(x^3+x+1)+atan(sqrt(1+a*x))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    @test G isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(G, :a => 0)
    @test isapprox((G(:x => z+h, :a => -2)-G(:x => z-h, :a => -2))/(2h),
                   ev(:(1/(x^3+x+1)+atan(sqrt(1+a*x))),z,-2); rtol = 2e-4, atol = 2e-5)

    SymEngine.@vars x a
    for f in (atan(sqrt(x)), atan(sqrt(x))/(sqrt(x)*(1+x)),
              x*exp(atan(x))/(1+x^2)^(3//2), exp(atan(x))/(1+x^2)^(3//2),
              acot(x), asec(x), acsc(x), acot(exp(x))/exp(x),
              acot(exp(a*x))/exp(a*x))
        F = Risch.integrate(f, x; domain = :complex)
        value(e,z,a0) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => z, a => a0)))
        for a0 in (-2, 2), z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
                                  2+0.02im, -2-0.02im), h in (1e-6, 1e-6im)
            @test isapprox((value(F,z+h,a0)-value(F,z-h,a0))/(2h), value(f,z,a0);
                           rtol = 2e-4, atol = 2e-5)
        end
    end
end

@testset "complex inverse trigonometric integration by parts" begin
    cases = (:(atan(x)), :(asin(x)), :(acos(x)),
             :(asin(x)^2), :(asin(x)/x^2), :(x*atan(x)),
             :(x^2*acos(x)), :(x*atan(x)^2),
             :(asin(a*x)), :(acos(a*x)), :(atan(a*x+b)), :(atan(1/x)),
             :(x+atan(x)))
    ev(e, z, a, b) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b)), e))
    for f in cases, verify in (true, false)
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity,
                                  domain = :complex, verify = verify)
        for (a, b) in ((2.0, 0.3), (-2.0, -0.3)),
            z in (0.4+0.3im, 0.4-0.3im, 2.0+0.02im, 2.0-0.02im,
                  -2.0+0.02im, -2.0-0.02im, 0.02+2im, -0.02+2im),
            h in (1e-6, 1e-6im)
            d = (ev(F,z+h,a,b)-ev(F,z-h,a,b))/(2h)
            @test isapprox(d, ev(f,z,a,b); rtol = 1e-4, atol = 2e-5)
        end
    end
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(atan(x-x)),)
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    # (atan(x) asin(x) since 2026-12-08: real mode's answer with polylogarithms, as a ComplexSpecialTerm)
    @test dok(Risch.risch_integrate(:(atan(x)*asin(x)), :x; build = Risch.expr_build, lift = identity,
                                    domain = :complex), :(atan(x)*asin(x)), :x)
    # (atan(x)⁴ since 2026-12-11: real mode's polylogarithm answer, its real parts as holomorphic continuations)
    @test dok(Risch.risch_integrate(:(atan(x)^4), :x; build = Risch.expr_build, lift = identity, domain = :complex),
              :(atan(x)^4), :x)
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(
        :(1/atan(x)), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    # (eᵃᵗᵃⁿ⁽ˣ⁾ since 2026-12-11, a ₂F₁ answer: only with HYP_ANSWERS, which the suite turns off)
    hyp = Risch.HYP_ANSWERS[]
    try
        Risch.HYP_ANSWERS[] = true
        @test dok(Risch.risch_integrate(:(exp(atan(x))), :x; build = Risch.expr_build, lift = identity, domain = :complex),
                  :(exp(atan(x))), :x)
        Risch.HYP_ANSWERS[] = false
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(
            :(exp(atan(x))), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    finally
        Risch.HYP_ANSWERS[] = hyp
    end
    f = :(1/(x^3+x+1) + x*atan(x))
    F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test F isa Risch.ComplexIntegralWithRootSums
    for z in (0.4+0.3im, 0.4-0.3im), h in (1e-6, 1e-6im)
        @test isapprox((F(:x => z+h)-F(:x => z-h))/(2h), ev(f,z,2,0);
                       rtol = 1e-4, atol = 2e-5)
    end
    G = Risch.risch_integrate(:(1/(x^3+x+1)+asin(a*x)), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    @test G isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(G, :a => 0)
    z, h = 0.4+0.3im, 1e-6im
    @test isapprox((G(:x => z+h, :a => -2)-G(:x => z-h, :a => -2))/(2h),
                   ev(:(1/(x^3+x+1)+asin(a*x)),z,-2,0); rtol = 1e-4, atol = 2e-5)
    SymEngine.@vars x a
    for f in (asin(x)^2, asin(x)/x^2, x*atan(x), x^2*acos(x), x*atan(x)^2, asin(a*x))
        F = Risch.integrate(f, x; domain = :complex)
        value(e,z,a0) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => z, a => a0)))
        for a0 in (-2, 2), z in (0.4+0.3im, 0.4-0.3im, 2+0.02im, -2-0.02im),
            h in (1e-6, 1e-6im)
            @test isapprox((value(F,z+h,a0)-value(F,z-h,a0))/(2h), value(f,z,a0);
                           rtol = 1e-4, atol = 2e-5)
        end
    end
end

@testset "complex derivative-matched substitutions" begin
    cases = (:(cos(2*x)*sqrt(4-sin(2*x))),
             :(x^5/sqrt(1-x^6)),
             :(x^2*(27+8*x^3)^(2//3)),
             :((sin(x)+cos(x))/(sin(x)-cos(x))^(1//3)),
             :(sqrt(1+3*cos(x)^2)*sin(2*x)),
             :(cos(x)*exp(2*sin(x))),
             :(sqrt(1+log(x))/x),
             :(exp(log(x))/x),
             :(a*cos(x)*sqrt(2+sin(x))))
    ev(e, z, a) = Core.eval(@__MODULE__, Expr(:let, Expr(:block, :(x = $z), :(a = $a)), e))
    for f in cases
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        for a in (-2.0, 3.0), z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im),
            h in (1e-6, 1e-6im)
            d = (ev(F, z+h, a) - ev(F, z-h, a))/(2h)
            @test isapprox(d, ev(f, z, a); rtol = 5e-5, atol = 2e-6)
        end
    end
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(
        :(cos(x)*cbrt(sin(x))), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    preserved = Risch.risch_integrate(:(exp(log(x))/x), :x;
                                      build = Risch.expr_build, lift = identity, domain = :complex)
    @test dok(preserved, :(exp(log(x))/x), :x)
    F = Risch.risch_integrate(:(1/(x^3+x+1) + a*cos(x)*sqrt(2+sin(x))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    @test F isa Risch.ComplexIntegralWithRootSums
    z, h = 0.4+0.3im, 1e-6im
    @test isapprox((F(:x => z+h, :a => 2) - F(:x => z-h, :a => 2))/(2h),
                   ev(:(1/(x^3+x+1) + a*cos(x)*sqrt(2+sin(x))), z, 2);
                   rtol = 5e-5, atol = 2e-6)
    G = Risch.risch_integrate(:(1/(x^3+x+1) + cos(x)*exp(a*sin(x))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    @test G isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(G, :a => 0)
    @test isapprox((G(:x => z+h, :a => -2) - G(:x => z-h, :a => -2))/(2h),
                   ev(:(1/(x^3+x+1) + cos(x)*exp(a*sin(x))), z, -2);
                   rtol = 5e-5, atol = 2e-6)

    SymEngine.@vars x a
    for f in (cos(2*x)*sqrt(4-sin(2*x)), x^5/sqrt(1-x^6),
              x^2*(27+8*x^3)^(2//3), sqrt(1+3*cos(x)^2)*sin(2*x),
              cos(x)*exp(2*sin(x)), a*cos(x)*sqrt(2+sin(x)))
        F = Risch.integrate(f, x; domain = :complex)
        value(e, z) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => z, a => -2)))
        for z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im), h in (1e-6, 1e-6im)
            @test isapprox((value(F,z+h)-value(F,z-h))/(2h), value(f,z); rtol = 5e-5, atol = 2e-6)
        end
    end
end

@testset "complex polynomial substitution multipliers" begin
    cases = (:(log(x)/(x*sqrt(1+log(x)))),
             :((log(x)^3+2*log(x))/(x*sqrt(1+log(x)))),
             :((sin(x)^2+3)*cos(x)*sqrt(2+sin(x))),
             :((a*log(x)+b)^2/(x*sqrt(1+log(x)))),
             :((sin(x)^2+3)*cos(x)*exp(sin(x))),
             :(cos(x)*(1+1/(1+sin(x))) /
                ((1+sin(x))^2*sqrt(1/(1+sin(x))))),
             :(log(x)/(x*(1+log(x))^(3//2))),
             :((1+log(x))^8/(x*sqrt(1+log(x)))))
    ev(e, z, a, b) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b)), e))
    for f in cases
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        for (a, b) in ((-2.0, 3.0), (1.5, -1.0)),
            z in (0.1+0.002im, 0.1-0.002im, 0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im),
            h in (1e-7, 1e-7im)
            d = (ev(F,z+h,a,b)-ev(F,z-h,a,b))/(2h)
            @test isapprox(d, ev(f,z,a,b); rtol = 1e-4, atol = 2e-5)
        end
    end
    F = Risch.risch_integrate(cases[1], :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test occursin("sqrt(1 + log(x))", string(F))
    @test occursin("log(x)", string(F))
    for f in (:((1+log(x))^9/(x*sqrt(1+log(x)))),
              :(cos(x)*sqrt(2+sin(x))/(2+sin(x))),
              :(cos(x)*sin(x)*sqrt(2+sin(x))/(3+sin(x))))
        @test Risch.integrate_complex_derivative_power(f, :x; build = Risch.expr_build, lift = identity) === nothing
    end
    G = Risch.risch_integrate(:(1/(x^3+x+1) + (sin(x)^2+1)*cos(x)*exp(a*sin(x))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    @test G isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(G, :a => 0)
    z, h = 0.4+0.3im, 1e-6im
    f = :(1/(x^3+x+1) + (sin(x)^2+1)*cos(x)*exp(a*sin(x)))
    @test isapprox((G(:x => z+h, :a => -2)-G(:x => z-h, :a => -2))/(2h),
                   ev(f,z,-2,0); rtol = 1e-4, atol = 2e-5)

    SymEngine.@vars x a b
    for f in (log(x)/(x*sqrt(1+log(x))),
              (log(x)^3+2*log(x))/(x*sqrt(1+log(x))),
              (sin(x)^2+3)*cos(x)*sqrt(2+sin(x)),
              (a*log(x)+b)^2/(x*sqrt(1+log(x))),
              (1+(2+cos(x))/(1+sin(x))) *
                  (-sin(x)/(1+sin(x))-cos(x)*(2+cos(x))/(1+sin(x))^2) *
                  sqrt((2+cos(x))/(1+sin(x))),
              (sin(x)^2+3)*cos(x)*exp(sin(x)))
        F = Risch.integrate(f, x; domain = :complex)
        value(e,z) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => z, a => -2, b => 3)))
        for z in (0.1+0.002im, 0.1-0.002im, 0.4+0.3im, -1.3-0.7im), h in (1e-7, 1e-7im)
            @test isapprox((value(F,z+h)-value(F,z-h))/(2h), value(f,z); rtol = 1e-4, atol = 2e-5)
        end
    end
end

@testset "complex functions of affine radicals" begin
    cases = (:(sin(sqrt(1+x))/sqrt(1+x)),
             :(sin((x-1)^(1//4))),
             :(2^sqrt(x)/sqrt(x)),
             :(exp(sqrt(x))), :(sin(sqrt(x))),
             :(exp(sqrt(a*x+b))),
             :(cos(sqrt(a*x+b))/sqrt(a*x+b)),
             :(x*exp(sqrt(1+x))),
             :(cos((1+x)^(1//3))*(1+x)^(2//3)))
    ev(e, z, a, b) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b)), e))
    for f in cases
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        for (a, b) in ((2.0, 1.0), (-2.0, 1.0)),
            z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im, -2.0+0.002im, -2.0-0.002im),
            h in (1e-6, 1e-6im)
            @test isapprox((ev(F,z+h,a,b)-ev(F,z-h,a,b))/(2h), ev(f,z,a,b);
                           rtol = 1e-4, atol = 2e-6)
        end
    end
    F = Risch.risch_integrate(:(exp(sqrt(x))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex, verify = false)
    @test occursin("sqrt(x)", string(F))
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(a^sqrt(x)),)
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    # (sin(√x) log x since 2026-12-08: real mode's answer with Si, as a ComplexSpecialTerm)
    @test dok(Risch.risch_integrate(:(sin(sqrt(x))*log(x)), :x; build = Risch.expr_build, lift = identity,
                                    domain = :complex), :(sin(sqrt(x))*log(x)), :x)
    # (real mode's NotElementary for a parameter-free integrand the complex routes refuse, since 2026-12-11)
    for f in (:(sin(sqrt(x^2+1))), :(sin(sqrt(x))*sqrt(x+1)))
        @test_throws Risch.NotElementary Risch.risch_integrate(
            f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    end
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(
        :(sin(cbrt(x))), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    G = Risch.risch_integrate(:(1/(x^3+x+1)+exp(sqrt(a*x+b))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    @test G isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(G, :a => 0)
    z, h = 0.4+0.3im, 1e-6im
    @test isapprox((G(:x => z+h, :a => -2, :b => 1)-G(:x => z-h, :a => -2, :b => 1))/(2h),
                   ev(:(1/(x^3+x+1)+exp(sqrt(a*x+b))),z,-2,1); rtol = 1e-4, atol = 2e-6)

    SymEngine.@vars x a b
    for f in (sin(sqrt(1+x))/sqrt(1+x), sin((x-1)^(1//4)),
              2^sqrt(x)/sqrt(x), exp(sqrt(x)), exp(sqrt(a*x+b)),
              cos(sqrt(a*x+b))/sqrt(a*x+b), x*exp(sqrt(1+x)))
        F = Risch.integrate(f, x; domain = :complex)
        value(e,z) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => z, a => -2, b => 1)))
        for z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im, -2+0.002im, -2-0.002im),
            h in (1e-6, 1e-6im)
            @test isapprox((value(F,z+h)-value(F,z-h))/(2h), value(f,z); rtol = 1e-4, atol = 2e-6)
        end
    end
end

@testset "complex nested radical chain rule" begin
    cases = (:(x/(sqrt(1+x^2)*sqrt(1+sqrt(1+x^2)))),
             :(1/(sqrt(x)*sqrt(1+sqrt(x)))),
             :(1/(sqrt(x)*sqrt(1+sqrt(x))^3)),
             :(a*x/(sqrt(1+x^2)*sqrt(b+sqrt(1+x^2)))),
             :(1/(sqrt(a*x+b)*sqrt(1+sqrt(a*x+b)))),
             :(1/(sqrt(x)*sqrt(1+sqrt(x))*sqrt(2+sqrt(1+sqrt(x))))))
    ev(e,z,a,b) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b)), e))
    for f in cases
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        for (a,b) in ((2.0,1.0),(-2.0,1.0)),
            z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
                  -2+0.003im, -2-0.003im), h in (1e-6,1e-6im)
            @test isapprox((ev(F,z+h,a,b)-ev(F,z-h,a,b))/(2h), ev(f,z,a,b);
                           rtol = 1e-4, atol = 2e-6)
        end
    end
    F = Risch.risch_integrate(first(cases), :x; build = Risch.expr_build, lift = identity,
                              domain = :complex, verify = false)
    @test occursin("sqrt(1 + sqrt(1 + x ^ 2))", string(F))
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(1/(sqrt(x)*sqrt(1+sqrt(x+1)))),)
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    for f in (:(1/(sqrt(x)*sqrt(1+cbrt(x)))),)
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(
            f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    end
    G = Risch.risch_integrate(:(1/(x^3+x+1)+1/(sqrt(a*x+b)*sqrt(1+sqrt(a*x+b)))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    @test G isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(G, :a => 0)
    z, h = 0.4+0.3im, 1e-6im
    @test isapprox((G(:x=>z+h,:a=>-2,:b=>1)-G(:x=>z-h,:a=>-2,:b=>1))/(2h),
                   ev(:(1/(x^3+x+1)+1/(sqrt(a*x+b)*sqrt(1+sqrt(a*x+b)))),z,-2,1);
                   rtol = 1e-4, atol = 2e-6)

    SymEngine.@vars x a b
    for f in (x/(sqrt(1+x^2)*sqrt(1+sqrt(1+x^2))),
              1/(sqrt(x)*sqrt(1+sqrt(x))),
              1/(sqrt(x)*sqrt(1+sqrt(x))^3),
              a*x/(sqrt(1+x^2)*sqrt(b+sqrt(1+x^2))),
              1/(sqrt(a*x+b)*sqrt(1+sqrt(a*x+b))))
        F = Risch.integrate(f, x; domain = :complex)
        value(e,z) = ComplexF64(SymEngine.N(SymEngine.subs(e, x=>z, a=>-2, b=>1)))
        for z in (0.4+0.3im,0.4-0.3im,-1.3+0.7im,-1.3-0.7im,-2+0.003im,-2-0.003im),
            h in (1e-6,1e-6im)
            @test isapprox((value(F,z+h)-value(F,z-h))/(2h), value(f,z); rtol = 1e-4, atol = 2e-6)
        end
    end
end

@testset "complex nested radical quotient" begin
    cases = (:(x/sqrt(1+x^2+(1+x^2)^(3//2))),
             :(a*x/sqrt(1+x^2+(1+x^2)^(3//2))),
             :(a*x/sqrt(b*(1+x^2)+c*(1+x^2)^(3//2))),
             :(x/sqrt(b*(1+a*x^2)+c*(1+a*x^2)^(3//2))))
    ev(e,z,a,b,c) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x=$z), :(a=$a), :(b=$b), :(c=$c)), e))
    for f in cases
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity,
                                  domain = :complex, verify = false)
        for (a,b,c) in ((2.0,1.0,3.0),(-2.0,-1.0,2.0)),
            z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
                  0.02+1.5im, -0.02+1.5im, 0.02-1.5im, -0.02-1.5im),
            h in (1e-6,1e-6im)
            @test isapprox((ev(F,z+h,a,b,c)-ev(F,z-h,a,b,c))/(2h), ev(f,z,a,b,c);
                           rtol = 1e-4, atol = 2e-6)
        end
    end
    f = first(cases)
    F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test dok(F, f, :x)
    for f in (:(x*(1+x^2)/sqrt(1+x^2+(1+x^2)^(3//2))),
              :(x/sqrt(1+x^2+(2+x^2)^(3//2))),
              :(x/sqrt(1+x^2+(1+x^2)^(1//3))))
        @test Risch.integrate_complex_nested_radical_quotient(f, :x;
            build = Risch.expr_build, lift = identity) === nothing
    end
    G = Risch.risch_integrate(:(1/(x^3+x+1)+a*x/sqrt(b*(1+x^2)+c*(1+x^2)^(3//2))), :x;
                              build = Risch.expr_build, lift = identity, domain = :complex)
    @test G isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(G, :c => 0)
    z, h = 0.4+0.3im, 1e-6im
    @test isapprox((G(:x=>z+h,:a=>2,:b=>1,:c=>3)-G(:x=>z-h,:a=>2,:b=>1,:c=>3))/(2h),
                   ev(:(1/(x^3+x+1)+a*x/sqrt(b*(1+x^2)+c*(1+x^2)^(3//2))),z,2,1,3);
                   rtol = 1e-4, atol = 2e-6)

    SymEngine.@vars x a b c
    for f in (x/sqrt(1+x^2+(1+x^2)^(3//2)),
              a*x/sqrt(b*(1+x^2)+c*(1+x^2)^(3//2)),
              x/sqrt(b*(1+a*x^2)+c*(1+a*x^2)^(3//2)))
        F = Risch.integrate(f,x; domain = :complex)
        value(e,z) = ComplexF64(SymEngine.N(SymEngine.subs(e,x=>z,a=>2,b=>1,c=>3)))
        for z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im, 0.02+1.5im, -0.02-1.5im),
            h in (1e-6,1e-6im)
            @test isapprox((value(F,z+h)-value(F,z-h))/(2h), value(f,z); rtol = 1e-4, atol = 2e-6)
        end
    end
end

@testset "complex algebraic tower output" begin
    cases = (:(exp(x)/(1+exp(2*x))), :(1/(sin(x)+cos(x))),
             :(1/(5+2*sin(x)-cos(x))), :(1/(1+2*cos(x))),
             :(1/(1+cos(x)/2)), :(sin(x)^2/(1+sin(x)^2)))
    ev(e, z) = Core.eval(@__MODULE__, Expr(:let, Expr(:block, :(x = $z)), e))
    for f in cases
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        for z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im, 3.0+0.4im, 3.0-0.4im),
            h in (1e-6, 1e-6im)
            @test isapprox((ev(F,z+h)-ev(F,z-h))/(2h), ev(f,z); rtol = 5e-5, atol = 2e-6)
        end
    end
    SymEngine.@vars x
    for f in (exp(x)/(1+exp(2*x)), 1/(sin(x)+cos(x)),
              1/(5+2*sin(x)-cos(x)), 1/(1+2*cos(x)),
              1/(1+cos(x)/2), sin(x)^2/(1+sin(x)^2))
        F = Risch.integrate(f, x; domain = :complex)
        value(e, z) = ComplexF64(SymEngine.N(SymEngine.subs(e, x => z)))
        for z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im), h in (1e-6, 1e-6im)
            @test isapprox((value(F,z+h)-value(F,z-h))/(2h), value(f,z); rtol = 5e-5, atol = 2e-6)
        end
    end
    T, u = Risch.build_tower(:x, "x")
    bd = Risch.Builder(Risch.expr_build, identity, :x, T.consts)
    for sq in (false, true)
        q = Risch.TowerQuadLog(Risch.Q(1), 2, u, one(u), sq)
        F = Base.ScopedValues.with(Risch.COMPLEX_OUT => true) do
            Risch.complex_algebraic_tower_term(bd, T, q)
        end
        for z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im), h in (1e-6, 1e-6im)
            @test isapprox((ev(F,z+h)-ev(F,z-h))/(2h), -4/(z^2-2); rtol = 5e-5, atol = 2e-6)
        end
    end
    T, f = Base.ScopedValues.with(Risch.PRESERVE_INPUT_LOGS => true) do
        Risch.build_tower(:(1/(sin(x)+cos(x))), "x")
    end
    L = length(T.levels)
    res = Risch.integrate_el(T, L, f)
    @test Risch.check_tower_exact(T, L, res, f)
    q = only(res.quads)
    @test q isa Risch.ExtQuadPair
    altered = Risch.ExtQuadPair(q.T2, 2*q.a, q.W)
    bad = Risch.ElemIntegral(res.v, res.logs, res.atans, Any[altered])
    @test !Risch.check_tower_exact(T, L, bad, f)
end

@testset "complex integration variable" begin
    cases = (:(x^2), :(1 / (1 + x^2)), :(1 / (x^2 - 2)),
             :((x + 1) / (x - 2)^2), :(1 / (x - a)), :((a * x + 1) / (x - a)))
    ev(e, z, a) = Core.eval(@__MODULE__, Expr(:let, Expr(:block, :(x = $z), :(a = $a)), e))
    for f in cases
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        for a in (-2.0, 3.0), z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            h = 1e-6
            d = (ev(F, z + h, a) - ev(F, z - h, a)) / (2h)
            @test isapprox(d, ev(f, z, a); rtol = 1e-5, atol = 1e-6)
        end
    end
    @test Risch.risch_integrate(:(x^2), :x; build = Risch.expr_build, lift = identity,
                                domain = :complex, verify = false) isa Expr
    @test (@integrate(x^2, x, domain = :complex)) isa Expr
    @test_throws Risch.NotElementary @integrate(tan(x) / x, x, domain = :complex)
    # (x tan(x) since 2026-12-11: real mode's Cl₂ answer, its real part as a holomorphic continuation)
    @test dok(Risch.risch_integrate(:(x * tan(x)), :x; build = Risch.expr_build, lift = identity, domain = :complex),
              :(x * tan(x)), :x)
    @test_throws Risch.RischNotImplemented @integrate(cbrt(x), x, domain = :complex)
    # (i in the integrand: the user opted into a complex variable)
    @test dok(Risch.risch_integrate(:(im * x), :x; build = Risch.expr_build, lift = identity, domain = :complex),
              :(im * x), :x)
    @test_throws Risch.RischNotImplemented @integrate(x, (x, 0, 1), domain = :complex)
    @test_throws Risch.RischNotImplemented Risch.integrate(1, (:x, 0, 1); domain = :complex)
    @test_throws ArgumentError Risch.risch_integrate(:x, :x; domain = :other)
    @test_throws ArgumentError @integrate(x, (x, 0, 1), domain = :other)
    # (the imaginary unit as a term type writes it, SymJ's (-1)^(1/2), or sqrt(-1): a constant, not a radical)
    for f in (:(1 / (x - (-1) ^ (1 // 2))), :(1 / (x - sqrt(-1))), :(1 / (x - (a + b * (-1) ^ (1 // 2)))),
              :(exp((-1) ^ (1 // 2) * x)), :(1 / sqrt(x ^ 2 + (-1) ^ (1 // 2))), :(exp((-1) ^ (1 // 2) * x ^ 2)))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    # (signs and sign ignored in complex mode: SymJ passes its assumptions as a sign oracle on every call)
    @test string(Risch.risch_integrate(:(1 / x), :x; build = Risch.expr_build, lift = identity, domain = :complex,
                                       signs = [:a => :positive])) == "log(x)"
    @test string(Risch.risch_integrate(:(1 / (x ^ 2 + a)), :x; build = Risch.expr_build, lift = identity,
                                       domain = :complex, sign = p -> 1)) ==
          string(Risch.risch_integrate(:(1 / (x ^ 2 + a)), :x; build = Risch.expr_build, lift = identity,
                                       domain = :complex))
    @test_throws Risch.TimedOut Risch.risch_integrate(:x, :x; domain = :complex, timeout = 0)
    @test_throws Risch.NotElementary Risch.in_call_state() do      # (real mode's, since 2026-12-11)
        Risch.risch_integrate(:(sqrt(-1 - x^3)), :x; domain = :complex)
    end
    @test string(@integrate(x^2, x)) == string(@integrate(x^2, x, domain = :real))
end

@testset "integration domain policy" begin
    # (a probe the two domains answer differently: real mode answers it, complex mode refuses it; atan(x)² until
    # 2026-12-11, when complex mode began answering it, then the elliptic x/(√(1 + x) √(1 - x + x²)), until complex
    # mode raised real mode's NotElementary for it)
    probe = :(Ei(1, a + b * x))
    @test Risch.CALL_DOMAIN[] === nothing
    @test_throws ArgumentError Risch.risch_integrate(:x, :x; domain = nothing)
    Base.ScopedValues.with(Risch.CALL_DOMAIN => :complex) do
        @test Risch.integration_domain(nothing) === :complex
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(probe, :x)
        @test_throws Risch.RischNotImplemented Risch.integrate(1, (:x, 0, 1))
        @test_throws Risch.RischNotImplemented Risch.integrate_expr(:x, (:x, 0, 1))
        @test_throws ArgumentError Risch.risch_integrate(:x, :x; domain = :real)
        @test_throws ArgumentError Risch.integrate_expr(:x, :x; domain = :real)
        F = Risch.risch_integrate(:(sqrt(x^2 + 1) + 1/(x^3 + x + 1)), :x;
                                  build = Risch.expr_build, lift = identity)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test dok(F, :(sqrt(x^2 + 1) + 1/(x^3 + x + 1)), :x)
        T, el = Risch.build_tower(:(sin(x)), "x")
        bd = Risch.Builder(Risch.expr_build, identity, :x, T.consts)
        @test_throws Risch.RischNotImplemented Risch.integrate_built(T, el, bd, true)
        @test_throws Risch.TimedOut Risch.in_call_state() do
            Risch.call_state().deadline = time_ns()
            Risch.risch_integrate(:x, :x)
        end
    end
    @test Risch.CALL_DOMAIN[] === nothing
    real_rs = Risch.risch_integrate(:(1 / (x^3 + x + 1)), :x;
                                    build = Risch.expr_build, lift = identity)
    @test real_rs isa Risch.IntegralWithRootSums
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(real_rs, :y; domain = :complex)
    observed = Symbol[]
    function nested_build(op, args...)
        if isempty(observed)
            push!(observed, Risch.CALL_DOMAIN[])
            @test_throws Risch.RischNotImplemented Risch.risch_integrate(probe, :x)
            @test_throws ArgumentError Risch.risch_integrate(:x, :x; domain = :real)
        end
        Risch.expr_build(op, args...)
    end
    Risch.risch_integrate(:(x + sqrt(x)), :x; build = nested_build, lift = identity, domain = :complex)
    @test observed == [:complex]
    Base.ScopedValues.with(Risch.CALL_DOMAIN => :real) do
        @test_throws ArgumentError Risch.risch_integrate(:x, :x; domain = :complex)
        @test Risch.risch_integrate(:(sin(x)), :x; build = Risch.expr_build, lift = identity) isa Expr
    end
    work(domain) = try
        Risch.risch_integrate(probe, :x; build = Risch.expr_build, lift = identity, domain = domain)
        :accepted
    catch err
        err isa Risch.RischNotImplemented || rethrow()
        :refused
    end
    tasks = [Threads.@spawn work(domain) for domain in repeat([:real, :complex], 8)]
    @test fetch.(tasks) == repeat([:accepted, :refused], 8)
    @test Risch.CALL_DOMAIN[] === nothing
end

@testset "complex linearity" begin
    cases = (:(x + sqrt(x^2 + 1)),
             :(sqrt(x^2 + 1) - 1 / sqrt(x^2 + 2)),
             :(-(sqrt(x^2 + 1) - x)),
             :(1 / (x^3 + x + 1) + sqrt(x^2 + 1)),
             :(x - sqrt((a*x + b)^2) / (x^2 + 1)),
             :(sqrt(x^2 + 1) - 1 / ((x^2 + a) * sqrt(x^2 + b))),
             :(1 / (x^3 + x + 1) - 1 / ((x^2 + a) * sqrt(x^2 + b)) + x))
    ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2]))), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        if F isa Risch.ComplexIntegralWithRootSums
            @test dok(F, f, :x)
        end
        for p in ((2.0, 3.0), (-2.0, 3.0), (1.0, -3.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(:x => w, :a => p[1], :b => p[2]) : ev(F, w, p)
            d = (value(z + h) - value(z - h)) / (2h)
            @test isapprox(d, ev(f, z, p); rtol = 5e-5, atol = 2e-6)
        end
    end
    F = @integrate(1 / (x^3 + x + 1) + sqrt(x^2 + a), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.specialize_parameters(F, :a => 2), :(1 / (x^3 + x + 1) + sqrt(x^2 + 2)), :x)
    F = @integrate(1 / (x^3 + x + 1) + sqrt(a*x + b), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.rename_parameters(F, :a => :c), :(1 / (x^3 + x + 1) + sqrt(c*x + b)), :x)
    @test dok(@integrate(1 / (x^3 + x + 1) + sqrt(x^2 + 1), x,
                          domain = :complex, verify = false), :(1 / (x^3 + x + 1) + sqrt(x^2 + 1)), :x)
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(x + asinh(x)), :(sqrt(x^2 + 1) + asinh(x)), :(2 * (sqrt(x) + sqrt(x + 1))))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    # (since 2026-12-08: real mode's RootSum and ₂F₁ answer, as ComplexRealRootSums, with ₂F₁ answers on; the suite
    # runs with them off, and then this is refused)
    hyp = Risch.HYP_ANSWERS[]
    try
        Risch.HYP_ANSWERS[] = true
        f = :(1 / (x^3 + x + 1) + sqrt(x^3 + 1))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
        Risch.HYP_ANSWERS[] = false
        @test_throws Risch.NotElementary Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity,
                                                               domain = :complex)
    finally
        Risch.HYP_ANSWERS[] = hyp
    end
    SymEngine.@vars x a b c
    for f in (x + sqrt(x^2 + 1),
              1/(x^3 + x + 1) - 1/((x^2 + a)*sqrt(x^2 + b)))
        F = Risch.integrate(f, x; domain = :complex)
        for (av, bv) in ((2, 3), (-2, 3)), z in (0.4 + 0.3im, -1.3 - 0.7im)
            h = 1e-6
            if F isa Risch.ComplexIntegralWithRootSums
                @test dok(F, f, x)
                value = w -> F(x => w, a => av, b => bv)
            else
                value = w -> ComplexF64(SymEngine.N(SymEngine.subs(F, x => w, a => av, b => bv)))
            end
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv)))
            @test isapprox((value(z+h) - value(z-h)) / (2h), expected; rtol = 5e-5, atol = 2e-6)
        end
    end
end

@testset "complex elementary exponential towers" begin
    cases = (:(exp(x)), :(x * exp(a*x + b)), :(sin(a*x + b)), :(cos(x)),
             :(sinh(x)), :(cosh(a*x)), :(x * cos(x)), :(sin(x)^2),
             :(exp(x) * cos(x)), :(exp(x)/(1 + exp(x))), :(1/(1 + exp(x))),
             :(1/(1 + cos(x))), :(x + sin(x) - sin(x)), :(sqrt(x^2 + 1) + sin(a*x)),
             :(1/(x^3 + x + 1) + exp(a*x)))
    ev(e, z, a, b) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b)), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        F isa Risch.ComplexIntegralWithRootSums && @test dok(F, f, :x)
        for (a, b) in ((2.0, 0.7), (-1.5, -0.3)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(:x => w, :a => a, :b => b) : ev(F, w, a, b)
            @test isapprox((value(z+h) - value(z-h)) / (2h), ev(f, z, a, b);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    F = @integrate(1/(x^3 + x + 1) + exp(a*x), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.specialize_parameters(F, :a => 2), :(1/(x^3 + x + 1) + exp(2*x)), :x)
    F = @integrate(1/(x^3 + x + 1) + sin(a*x), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.specialize_parameters(F, :a => -2), :(1/(x^3 + x + 1) + sin(-2*x)), :x)
    loginput = :(exp(x)/(1 + exp(x)))
    loganswer = @integrate($loginput, x, domain = :complex)
    for z in (2 + (pi - 0.02)im, 2 + (pi + 0.02)im,
              2 + (-pi - 0.02)im, 2 + (-pi + 0.02)im), h in (1e-6, 1e-6im)
        @test isapprox((ev(loganswer, z+h, 1, 1) - ev(loganswer, z-h, 1, 1)) / (2h),
                       ev(loginput, z, 1, 1); rtol = 5e-5, atol = 2e-6)
    end
    @test @integrate(exp(x), x, domain = :complex, verify = false) isa Expr
    @test dok(Risch.risch_integrate(:(exp(im*x)), :x; build = Risch.expr_build, lift = identity, domain = :complex),
              :(exp(im*x)), :x)
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(sin(log(x))),)
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    for f in (:(log(exp(x))*x), :(exp(x^a)))
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    SymEngine.@vars x a b
    for f in (exp(x), x*exp(a*x+b), sin(a*x+b), cos(x),
              exp(x)/(1+exp(x)), 1/(1+cos(x)))
        F = Risch.integrate(f, x; domain = :complex)
        for (av, bv) in ((2, 1), (-2, -1)), z in (0.4 + 0.3im, -1.3 - 0.7im)
            val(t, w) = ComplexF64(SymEngine.N(SymEngine.subs(t, x => w, a => av, b => bv)))
            for h in (1e-6, 1e-6im)
                @test isapprox((val(F, z+h) - val(F, z-h)) / (2h), val(f, z);
                               rtol = 5e-5, atol = 2e-6)
            end
        end
    end
end

@testset "complex rational-argument meromorphic towers" begin
    ev(e, z, a) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a)), e))
    cases = (:(x^2*exp(x^3)), :(x^3*exp(x^4)), :(exp(1/x)/x^2),
             :(x*cos(x^2)), :(sin(1/x)/x^2), :(x*exp(x^2)/(1+exp(x^2))),
             :(x*exp(x^2)*cos(x^2)), :(x*exp(x^2)*sin(x^2)),
             :(x*exp(a*x^2)), :(exp(1/x)/x), :(sin(x^2)/x),
             :(cos(x^2)/x), :(sin(1/x)/(x^2*(1+cos(1/x)))),
             :(x*exp(a*x^2)/(exp(3*a*x^2)+exp(a*x^2)+1)),
             :(1/(x^3+x+1)+x*exp(a*x^2)))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        F isa Risch.ComplexIntegralWithRootSums && @test dok(F, f, :x)
        for a in (2.0, -1.5),
            z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
                  1+0.02im, 1-0.02im, -1+0.02im, -1-0.02im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(:x => w, :a => a) : ev(F, w, a)
            @test isapprox((value(z+h)-value(z-h))/(2h), ev(f, z, a);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    @test @integrate(x^2*exp(x^3), x, domain = :complex, verify = false) isa Expr
    F = @integrate(1/(x^3+x+1)+x*exp(a*x^2), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.specialize_parameters(F, :a => 2), :(1/(x^3+x+1)+x*exp(2*x^2)), :x)
    F = @integrate(x*exp(a*x^2)/(exp(3*a*x^2)+exp(a*x^2)+1), x, domain = :complex)
    @test F isa Risch.ComplexIntegralWithRootSums
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.specialize_parameters(F, :a => -2), :(x*exp(-2*x^2)/(exp(3*(-2)*x^2)+exp(-2*x^2)+1)), :x)
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(exp(log(x))),)
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    for f in (:(exp(x^a)),)
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end

    SymEngine.@vars x a
    for f in (x^2*exp(x^3), exp(1/x)/x^2, x*cos(x^2),
              x*exp(x^2)/(1+exp(x^2)), x*exp(a*x^2),
              sin(x^2)/x, cos(x^2)/x,
              x*exp(a*x^2)/(exp(3*a*x^2)+exp(a*x^2)+1),
              1/(x^3+x+1)+x*exp(a*x^2))
        F = Risch.integrate(f, x; domain = :complex)
        for av in (2, -2), z in (0.4+0.3im, -1.3-0.7im), h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(x => w, a => av) : Risch.term_value(SymEngine.subs(F, a => av), "x", w)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av)))
            @test isapprox((value(z+h)-value(z-h))/(2h), expected; rtol = 5e-5, atol = 2e-6)
        end
    end
end

@testset "complex logarithmic and meromorphic towers" begin
    ev(e, z, a, b) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b)), e))
    cases = (:(log(x)), :(log(-x)), :(x*log(x^2)), :(log(x)^2/x),
             :(log((x + 1)/(x - 1))), :(x*log(a*x + b)),
             :(log(x) + log(-x)), :(1/(x^3 + x + 1) + log(a*x)),
             :(tan(x)), :(cot(x)), :(sec(x)^2), :(csc(x)^2),
             :(tanh(a*x+b)), :(coth(x)), :(sech(x)^2), :(csch(x)^2),
             :(x + tan(x)))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        F isa Risch.ComplexIntegralWithRootSums && @test dok(F, f, :x)
        for (a, b) in ((2.0, 0.7), (-1.5, -0.3)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(:x => w, :a => a, :b => b) : ev(F, w, a, b)
            @test isapprox((value(z+h) - value(z-h)) / (2h), ev(f, z, a, b);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    # Principal logs on opposite sides of each cut must remain the written input.
    for f in (:(x*log(x)), :(x*log(-x)), :(x*log(x^2)))
        F = @integrate($f, x, domain = :complex)
        for z in (1 + 0.02im, 1 - 0.02im, -1 + 0.02im, -1 - 0.02im,
                  0.02 + 1im, -0.02 + 1im, 0.02 - 1im, -0.02 - 1im), h in (1e-6, 1e-6im)
            @test isapprox((ev(F, z+h, 1, 1) - ev(F, z-h, 1, 1)) / (2h),
                           ev(f, z, 1, 1); rtol = 5e-5, atol = 2e-6)
        end
    end
    F = @integrate(1/(x^3 + x + 1) + log(a*x), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.specialize_parameters(F, :a => -2), :(1/(x^3 + x + 1) + log(-2*x)), :x)
    F = @integrate(1/(x^3 + x + 1) + log(a*x + b), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0, :b => 0)
    @test @integrate(log(x)^2/x, x, domain = :complex, verify = false) isa Expr
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(log(x)*log(-x)), :(log(x)*log(x^2)), :(log(x)*log(2*x)), :(sin(log(x))), :(exp(log(x))))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    # (real mode's NotElementary for a parameter-free integrand the complex routes refuse, since 2026-12-11)
    for f in (:(log(log(x))*log(-log(x))), :(log(log(x))*log(log(x)^2)))
        @test_throws Risch.NotElementary Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    for f in (:(x*log(exp(x))), :(log(x-x)))
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    SymEngine.@vars x a
    for f in (log(x), log(x^2)*x, log(a*x)*x, tan(x), sec(x)^2, tanh(a*x))
        F = Risch.integrate(f, x; domain = :complex)
        for av in (2, -2), z in (0.4 + 0.3im, -1.3 - 0.7im), h in (1e-6, 1e-6im)
            val(t, w) = ComplexF64(SymEngine.N(SymEngine.subs(t, x => w, a => av)))
            @test isapprox((val(F, z+h) - val(F, z-h)) / (2h), val(f, z);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    F = Risch.integrate(1/(x^3 + x + 1) + log(a*x), x; domain = :complex)
end

@testset "complex mixed logarithmic and meromorphic towers" begin
    ev(e, z, a, b, c) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b), :(c = $c)), e))
    cases = (:(exp(x)*log(x)), :(log(x)*exp(x)), :(x*exp(x)*log(x)),
             :(exp(x)*log(-x)), :(exp(x)*log(x+1)),
             :(exp(a*x+b)*log(c*x+1)), :(cos(x)*log(x)), :(log(x)*cos(x)),
             :(sin(x)*log(x)), :(log(x)*sin(x)), :(x*exp(x^2)*log(x)),
             :(log(x)*exp(1/x)/x^2), :(exp(x)*log(x)+1/(x^3+x+1)),
             :(exp(x)*log(x+1)+exp(x)*log(x)))
    points = (-2.4+0.02im, -2.4-0.02im, -0.5+0.02im, -0.5-0.02im,
              0.5+0.02im, 0.5-0.02im, 2.4+0.02im, 2.4-0.02im,
              0.02+1.1im, -0.02+1.1im, 0.02-1.1im, -0.02-1.1im)
    for f in cases
        F = @integrate($f, x, domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test dok(F, f, :x)
        for (a, b, c) in ((2.0, 0.7, 0.3), (-1.5, -0.4, -0.7)),
            z in points, h in (1e-6, 1e-6im)
            d = (F(:x => z+h, :a => a, :b => b, :c => c) -
                 F(:x => z-h, :a => a, :b => b, :c => c))/(2h)
            @test isapprox(d, ev(f, z, a, b, c); rtol = 5e-5, atol = 2e-6)
        end
    end
    for f in (:(cos(x)*log(x)), :(log(x)*cos(x)))
        @test occursin("sinint(", string(@integrate($f, x, domain = :complex)))
    end
    for f in (:(sin(x)*log(x)), :(log(x)*sin(x)))
        @test occursin("cosint(", string(@integrate($f, x, domain = :complex)))
    end
    for f in (:(exp(x)*log(x)), :(log(x)*exp(x)))
        T, el = Base.ScopedValues.with(() -> Risch.build_tower(f, "x"), Risch.PRESERVE_INPUT_LOGS => true)
        q = only(Risch.integrate_el(T, length(T.levels), el).quads)
        @test Risch.check_complex_ei(T, q)
        @test !Risch.check_complex_ei(T, Risch.SpecialTerm(q.fn, q.c, q.p+1, q.z, q.A, q.deriv))
        @test !Risch.check_complex_ei(T, Risch.SpecialTerm(
            q.fn, q.c, q.p, q.z, q.A, Risch.lq(T, Risch.Q(2), Risch.levelof(T, q.deriv))*q.deriv))
    end
    F = @integrate(exp(a*x+b)*log(c*x+1), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test_throws ArgumentError Risch.specialize_parameters(F, :c => 0)
    G = Risch.specialize_parameters(F, :a => -2, :b => 1, :c => 2)
    @test dok(G, :(exp(-2*x+1)*log(2*x+1)), :x)
    z, h = 0.4+0.3im, 1e-6im
    @test isapprox((G(z+h)-G(z-h))/(2h), ev(:(exp(a*x+b)*log(c*x+1)), z, -2, 1, 2);
                   rtol = 5e-5, atol = 2e-6)
    @test @integrate(exp(x)*log(x), x, domain = :complex, verify = false) isa Risch.ComplexIntegralWithRootSums
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(exp(log(x))), :(sin(log(x))*log(x)))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:(log(exp(x))*exp(x)), :x;
        build = Risch.expr_build, lift = identity, domain = :complex)
    # (real mode's NotElementary for a parameter-free integrand the complex routes refuse, since 2026-12-11)
    for f in (:(exp(x)*log(x)*log(-x)), :(exp(x)*log(x)*log(x^2)))
        @test_throws Risch.NotElementary Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    SymEngine.@vars x a b c
    for f in (exp(x)*log(x), exp(x)*log(-x), exp(a*x+b)*log(c*x+1),
              cos(x)*log(x), sin(x)*log(x), x*exp(x^2)*log(x),
              exp(x)*log(x)+1/(x^3+x+1))
        F = Risch.integrate(f, x; domain = :complex)
        @test dok(F, f, x)
        for (av, bv, cv) in ((2, 1, 2), (-2, -1, -2)),
            z in (-1.5+0.02im, -1.5-0.02im, 0.4+0.3im, 0.4-0.3im),
            h in (1e-6, 1e-6im)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv, c => cv)))
            @test isapprox((F(x => z+h, a => av, b => bv, c => cv) -
                            F(x => z-h, a => av, b => bv, c => cv))/(2h),
                           expected; rtol = 5e-5, atol = 2e-6)
        end
    end
    F = Risch.integrate(exp(a*x+b)*log(c*x+1), x; domain = :complex)
end

@testset "complex logarithms of exponential expressions" begin
    ev(e, z, a, c) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(c = $c)), e))
    cases = (:(exp(x)*log(1+exp(x))/(1+exp(x))),
             :(log(1+exp(x))*exp(x)/(1+exp(x))),
             :(exp(x)*log(1+exp(x))),
             :(exp(x)*log(1+exp(x))^2/(1+exp(x))),
             :(exp(x)/((1+exp(x))*log(1+exp(x)))),
             :(x*exp(x^2)*log(1+exp(x^2))/(1+exp(x^2))),
             :(cos(x)*log(1+sin(x))/(1+sin(x))),
             :(1/(x^3+x+1)+exp(a*x)*log(c+exp(a*x))/(c+exp(a*x))))
    points = (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
              1+(pi-0.03)im, 1+(pi+0.03)im,
              1+(-pi-0.03)im, 1+(-pi+0.03)im)
    for f in cases
        F = @integrate($f, x, domain = :complex)
        F isa Risch.ComplexIntegralWithRootSums && @test dok(F, f, :x)
        for (a, c) in ((2.0, 2.0), (-1.5, 0.7)), z in points, h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(:x => w, :a => a, :c => c) : ev(F, w, a, c)
            @test isapprox((value(z+h)-value(z-h))/(2h), ev(f, z, a, c);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    f = :(exp(x)*log(1+exp(x))/(1+exp(x)))
    F = @integrate($f, x, domain = :complex)
    for z in (1+(pi-0.03)im, 1+(pi+0.03)im, 1+(-pi-0.03)im, 1+(-pi+0.03)im)
        @test isapprox(ev(F, z, 1, 1), log(1+exp(z))^2/2; rtol = 1e-12, atol = 1e-12)
    end
    @test @integrate($f, x, domain = :complex, verify = false) isa Expr
    F = @integrate(1/(x^3+x+1)+exp(a*x)*log(c+exp(a*x))/(c+exp(a*x)), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    G = Risch.specialize_parameters(F, :a => -2, :c => 0)
    for z in (0.4+0.3im, 0.4+2im, 0.4-2im), h in (1e-6, 1e-6im)
        @test isapprox((G(z+h)-G(z-h))/(2h),
                       ev(:(1/(x^3+x+1)+exp(a*x)*log(c+exp(a*x))/(c+exp(a*x))), z, -2, 0);
                       rtol = 5e-5, atol = 2e-6)
    end
    for f in (:(exp(x)*log(exp(x))), :(exp(x)*log(-exp(x))),
              :(exp(x)*log(1+exp(x))*log((1+exp(x))^2)))
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    # (exp(log w) = w for every w ≠ 0: answered since 2026-12-08 by the principal-power rewrite after the complex
    # routes refuse, x + exp(x) and (x + 1) log(1 + x) - x)
    for f in (:(exp(log(1+exp(x)))), :(log(1+exp(log(x)))))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    @test_throws ArgumentError Risch.complex_check_log_specialization(
        :(log(c+exp(a*x))), Dict("a" => 0, "c" => -1), "x")

    SymEngine.@vars x a c
    for f in (exp(x)*log(1+exp(x))/(1+exp(x)),
              exp(x)*log(1+exp(x)), cos(x)*log(1+sin(x))/(1+sin(x)),
              1/(x^3+x+1)+exp(a*x)*log(c+exp(a*x))/(c+exp(a*x)))
        F = Risch.integrate(f, x; domain = :complex)
        for (av, cv) in ((2, 2), (-2, 1)),
            z in (0.4+0.3im, -1.3-0.7im, 1+(pi-0.03)im, 1+(pi+0.03)im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(x => w, a => av, c => cv) : Risch.term_value(SymEngine.subs(F, a => av, c => cv), "x", w)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, c => cv)))
            @test isapprox((value(z+h)-value(z-h))/(2h), expected; rtol = 5e-5, atol = 2e-6)
        end
    end
    F = Risch.integrate(1/(x^3+x+1)+exp(a*x)*log(c+exp(a*x))/(c+exp(a*x)), x; domain = :complex)
end

@testset "complex multiple and nested logarithms" begin
    ev(e, z, a) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a)), e))
    cases = (:(log(x+1)/x + log(x)/(x+1)),
             :(log(a*x+1)/x + a*log(x)/(a*x+1)),
             :(log(log(x))/(x*log(x))),
             :(log(log(x))^2/(x*log(x))),
             :(log(log(a*x))/(x*log(a*x))))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for a in (2.0, -2.0),
            z in (-1.5 + 0.02im, -1.5 - 0.02im, -0.5 + 0.02im, -0.5 - 0.02im,
                  0.5 + 0.02im, 0.5 - 0.02im, 1.5 + 0.02im, 1.5 - 0.02im),
            h in (1e-6, 1e-6im)
            @test isapprox((ev(F, z+h, a) - ev(F, z-h, a)) / (2h), ev(f, z, a);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    @test @integrate(log(log(x))/(x*log(x)), x, domain = :complex, verify = false) isa Expr
    @test Risch.PRESERVE_INPUT_LOGS[] === false
    for t in (:(log(log(a*x+1))), :(log(log(a*log(x)+1))), :(log(log(a*x))))
        @test_throws ArgumentError Risch.complex_check_log_specialization(t, Dict("a" => 0), "x")
    end
    @test Risch.complex_check_log_specialization(:(log(log(a*x+2))), Dict("a" => 0), "x") === nothing

    SymEngine.@vars x a
    for f in (log(x+1)/x + log(x)/(x+1),
              log(a*x+1)/x + a*log(x)/(a*x+1),
              log(log(x))/(x*log(x)),
              log(log(a*x))/(x*log(a*x)))
        F = Risch.integrate(f, x; domain = :complex)
        for av in (2, -2), z in (-1.5 + 0.02im, -1.5 - 0.02im,
                                  0.5 + 0.02im, 0.5 - 0.02im), h in (1e-6, 1e-6im)
            val(t, w) = ComplexF64(SymEngine.N(SymEngine.subs(t, x => w, a => av)))
            @test isapprox((val(F, z+h) - val(F, z-h)) / (2h), val(f, z);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
end

@testset "complex tower RootSums" begin
    cases = (:(1/(x*(log(x)^3 + log(x) + 1))),
             :(log(x)^2/(x*(log(x)^3 + log(x) + 1)^2)),
             :(exp(x)/(exp(3*x) + exp(x) + 1)),
             :(1/(exp(3*x) + exp(x) + 1)),
             :(cos(x)/(sin(x)^3 + sin(x) + 1)),
             :(exp(x) + 1/(x^3 + x + 1)),
             :(exp(x)/(exp(3*x) + a*exp(x) + 1)),
             :(1/(x*(log(x)^3 + a*log(x) + 1))),
             :(1/(x*log(x)*(log(log(x))^3 + a*log(log(x)) + 1))))
    ev(e, z, a) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a)), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test any(rs -> rs isa Risch.ComplexTowerRootSum, F.rootsums)
        @test dok(F, f, :x)
        for a in (2.0, -2.0), z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im),
            h in (1e-6, 1e-6im)
            d = (F(:x => z+h, :a => a) - F(:x => z-h, :a => a)) / (2h)
            @test isapprox(d, ev(f, z, a); rtol = 5e-5, atol = 2e-6)
        end
    end
    f = :(exp(x)/(exp(3*x) + a*exp(x) + 1))
    F = @integrate($f, x, domain = :complex)
    G = Risch.rename_parameters(F, :a => :b)
    @test dok(G, :(exp(x)/(exp(3*x) + b*exp(x) + 1)), :x)
    for a in (0, 2, -3)
        H = Risch.specialize_parameters(F, :a => a)
        @test dok(H, :(exp(x)/(exp(3*x) + $a*exp(x) + 1)), :x)
        z, h = 0.4 + 0.3im, 1e-6im
        @test isapprox((H(z+h)-H(z-h))/(2h), ev(f, z, a); rtol = 5e-5, atol = 2e-6)
    end
    F = @integrate(exp(x)/(exp(3*x) + a*exp(x) + 2), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => -3)
    @test_throws Risch.RischError F(:x => 0.4 + 0.3im, :a => -3)
    F = @integrate(1/(x*(log(x)^3 + log(x) + 1)), x, domain = :complex)
    for z in (-1 + 0.02im, -1 - 0.02im), h in (1e-6, 1e-6im)
        @test isapprox((F(z+h)-F(z-h))/(2h),
                       ev(:(1/(x*(log(x)^3 + log(x) + 1))), z, 0); rtol = 5e-5, atol = 2e-6)
    end
    f = :(1/(x*log(x)*(log(log(x))^3 + a*log(log(x)) + 1)))
    F = @integrate($f, x, domain = :complex)
    H = Risch.specialize_parameters(F, :a => -2)
    @test dok(H, :(1/(x*log(x)*(log(log(x))^3 + -2*log(log(x)) + 1))), :x)
    @test dok(Risch.rename_parameters(F, :a => :b), :(1/(x*log(x)*(log(log(x))^3 + b*log(log(x)) + 1))), :x)
    for z in (-1 + 0.02im, -1 - 0.02im, 0.5 + 0.02im, 0.5 - 0.02im),
        h in (1e-6, 1e-6im)
        @test isapprox((H(z+h)-H(z-h))/(2h), ev(f, z, -2); rtol = 5e-5, atol = 2e-6)
    end
    F = @integrate(1/(x^3+x+1) + a*log(log(a*x+1))/((a*x+1)*log(a*x+1)),
                   x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.specialize_parameters(F, :a => 2), :(1/(x^3+x+1) + 2*log(log(2*x+1))/((2*x+1)*log(2*x+1))), :x)
    f = :(sqrt(x^2 + 1) - exp(x)/(exp(3*x) + a*exp(x) + 1))
    F = @integrate($f, x, domain = :complex)
    @test F isa Risch.ComplexIntegralWithRootSums
    @test dok(F, f, :x)
    H = Risch.specialize_parameters(F, :a => 2)
    z, h = 0.4 + 0.3im, 1e-6im
    @test isapprox((H(z+h)-H(z-h))/(2h), ev(f, z, 2); rtol = 5e-5, atol = 2e-6)
    SymEngine.@vars x a b
    for f in (exp(x)/(exp(3*x) + a*exp(x) + 1),
              1/(x*log(x)*(log(log(x))^3 + a*log(log(x)) + 1)),
              cos(x)/(sin(x)^3 + sin(x) + 1), exp(x) + 1/(x^3 + x + 1))
        S = Risch.integrate(f, x; domain = :complex)
        @test S isa Risch.ComplexIntegralWithRootSums
        @test dok(S, f, x)
        for av in (2, -2), z in (0.4 + 0.3im, -1.3 - 0.7im), h in (1e-6, 1e-6im)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av)))
            @test isapprox((S(x => z+h, a => av)-S(x => z-h, a => av))/(2h),
                           expected; rtol = 5e-5, atol = 2e-6)
        end
        if occursin("a", string(f))
        end
    end
    S = Risch.integrate(1/(x^3+x+1) + a*log(log(a*x+1))/((a*x+1)*log(a*x+1)),
                        x; domain = :complex)
end

@testset "complex rational partial fractions" begin
    cases = (:(1 / (x^3 + x + 1)), :((x + 1) / (x^4 + 3x + 2)^2),
             :(1 / ((x^2 + a) * (x^2 + b))), :((x^3 + a) / (x^4 + b*x + c)))
    ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2])), :(c = $(p[3]))), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        @test F isa Union{Risch.ComplexIntegralWithRootSums, Expr}
        for p in ((2.0, 3.0, 1.0), (-2.0, 3.0, 1.0), (1.0, -3.0, -2.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            for h in (1e-6, 1e-6im)
                value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                    F(:x => w, :a => p[1], :b => p[2], :c => p[3]) : ev(F, w, p)
                d = (value(z + h) - value(z - h)) / (2h)
                @test isapprox(d, ev(f, z, p); rtol = 5e-5, atol = 2e-6)
            end
        end
    end
end

@testset "complex rational expressions in a quadratic square root" begin
    cases = (:(1/(1 + sqrt(x^2 + 1))),
             :(1/(x + sqrt(x^2 + 1))),
             :(1/(1 + sqrt(x^2 - 1))),
             :((x^2 + 1)^(3//2)),
             :(x * (x^2 + 1)^(3//2)),
             :((x + sqrt(x^2 + 1))/(x^3 + 1 + sqrt(x^2 + 1))))
    ev(e, z) = Core.eval(@__MODULE__, Expr(:let, Expr(:block, :(x = $z)), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        F isa Risch.ComplexIntegralWithRootSums && @test dok(F, f, :x)
        for z in (-1.5 + 0.02im, -1.5 - 0.02im, -0.5 + 0.02im, -0.5 - 0.02im,
                  0.5 + 0.02im, 0.5 - 0.02im, 1.5 + 0.02im, 1.5 - 0.02im,
                  0.02 + 1.5im, -0.02 + 1.5im, 0.02 - 1.5im, -0.02 - 1.5im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ? F(w) : ev(F, w)
            @test isapprox((value(z+h) - value(z-h)) / (2h), ev(f, z);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    @test @integrate(1/(1 + sqrt(x^2 + 1)), x, domain = :complex, verify = false) isa Expr
    @test 0.0im in Risch.complex_pole_roots(ComplexF64[0, -1, 2, 0, 0, 1], ComplexF64[1])
    @test_throws Risch.RischError Risch.complex_pole_roots(ComplexF64[0, 0, 1], ComplexF64[1])
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(1/(sqrt(x) + sqrt(x+1))), :(1/(1 + sqrt((x+1)^2))), :(1/(1 + sqrt(x^2+a))))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    # (since 2026-12-08: real mode's ₂F₁ answer, as a ComplexRealRootSum, with ₂F₁ answers on)
    let hyp = Risch.HYP_ANSWERS[]
        Risch.HYP_ANSWERS[] = true
        try
            @test dok(Risch.risch_integrate(:(1/(1 + sqrt(x^3+1))), :x; build = Risch.expr_build, lift = identity,
                                            domain = :complex), :(1/(1 + sqrt(x^3+1))), :x)
        finally
            Risch.HYP_ANSWERS[] = hyp
        end
    end
    for f in (:(1/(1 + cbrt(x^2+1))),)
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    SymEngine.@vars x
    for f in (1/(1 + sqrt(x^2 + 1)), 1/(1 + sqrt(x^2 - 1)),
              (x + sqrt(x^2 + 1))/(x^3 + 1 + sqrt(x^2 + 1)))
        F = Risch.integrate(f, x; domain = :complex)
        F isa Risch.ComplexIntegralWithRootSums && @test dok(F, f, x)
        for z in (-1.5 + 0.02im, -1.5 - 0.02im, 0.5 + 0.02im, 0.5 - 0.02im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ? F(x => w) :
                       ComplexF64(SymEngine.N(SymEngine.subs(F, x => w)))
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z)))
            @test isapprox((value(z+h) - value(z-h))/(2h), expected; rtol = 5e-5, atol = 2e-6)
        end
    end
end

@testset "complex branch-sensitive fallback gates" begin
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(sqrt(1 + sqrt(x^2 + 1))), :(1/(sqrt(x) + sqrt(x+1))))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    for f in (:(log(x^2 - 1)/(x + 2)),)
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    SymEngine.@vars x
    for f in (log(x^2 - 1)/(x + 2),)
        @test_throws Risch.RischNotImplemented Risch.integrate(f, x; domain = :complex)
    end
end

@testset "complex Gaussian error functions" begin
    ev(e, z, a, b, c) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b), :(c = $c),
             :(erf = $(Risch.erf)), :(erfi = $(Risch.erfi))), e))
    cases = (:(exp(-x^2)), :(exp(x^2)), :(exp(-x^2+x+1)),
             :(x^2*exp(-x^2)), :(x*exp(x^2)),
             :(exp(a*x^2+b*x+c)), :(x^2*exp(a*x^2+b*x+c)),
             :(exp(x^2)+exp(-x^2)),
             :(1/(x^3+x+1)+exp(-a*x^2)))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        F isa Risch.ComplexIntegralWithRootSums && @test dok(F, f, :x)
        for (a, b, c) in ((2.0, 0.3, -0.5), (-1.5, -0.4, 0.2)),
            z in (0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
                  0.02+1.1im, -0.02+1.1im, 0.02-1.1im, -0.02-1.1im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(:x => w, :a => a, :b => b, :c => c) : ev(F, w, a, b, c)
            @test isapprox((value(z+h)-value(z-h))/(2h), ev(f, z, a, b, c);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    @test @integrate(exp(-x^2), x, domain = :complex, verify = false) isa Expr
    F = @integrate(1/(x^3+x+1)+exp(-a*x^2), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test_throws Risch.RischError F(:x => 0.4+0.3im, :a => 0)
    @test dok(Risch.rename_parameters(F, :a => :b), :(1/(x^3+x+1)+exp(-b*x^2)), :x)
    for a in (2, -2)
        G = Risch.specialize_parameters(F, :a => a)
        z, h = 0.4+0.3im, 1e-6im
        @test isapprox((G(z+h)-G(z-h))/(2h), ev(:(1/(x^3+x+1)+exp(-a*x^2)), z, a, 0, 0);
                       rtol = 5e-5, atol = 2e-6)
    end
    T, el = Risch.build_tower(:(exp(-x^2+x)), "x")
    q = only(Risch.integrate_el(T, 1, el).quads)
    @test Risch.check_complex_gaussian(T, q)
    bad = Risch.SpecialTerm(q.fn, q.c, q.p + 1, q.z, q.A, q.deriv)
    @test !Risch.check_complex_gaussian(T, bad)
    bad = Risch.SpecialTerm(q.fn, q.c, q.p, q.z, q.A, Risch.lq(T, Risch.Q(2), 1)*q.deriv)
    @test !Risch.check_complex_gaussian(T, bad)
    function no_erf_build(op, args...)
        op in (Risch.erf, Risch.erfi) && throw(MethodError(op, args))
        Risch.expr_build(op, args...)
    end
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:(exp(x^2)), :x;
        build = no_erf_build, lift = identity, domain = :complex)
    evreal(e, x) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $x), :(erf = $(Risch.erf)), :(erfi = $(Risch.erfi))), e))
    for f in (:(exp(x^2)), :(x^2*exp(-x^2)))
        G = @integrate($f, x, domain = :real)
        for x in (-1.0, 0.4, 1.0)
            h = 1e-6
            @test isapprox((evreal(G, x+h)-evreal(G, x-h))/(2h), evreal(f, x);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    @test_throws Risch.NotElementary Risch.risch_integrate(:(exp(x^3)), :x;
        build = Risch.expr_build, lift = identity, domain = :complex)
    # (since 2026-12-08: real mode's erfi answers after the complex routes' NotElementary)
    for f in (:(exp(x^2)*sin(x)), :(exp(x^2+x)*exp(x^2-x)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test occursin("erfi", string(F)) && dok(F, f, :x)
    end
    for f in (:(exp(x^2)*log(x)),)
        @test_throws Risch.NotElementary Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    SymEngine.@vars x a b c
    for f in (exp(x^2), exp(-x^2), exp(a*x^2+b*x+c),
              x^2*exp(a*x^2+b*x+c), 1/(x^3+x+1)+exp(-a*x^2))
        F = Risch.integrate(f, x; domain = :complex)
        for (av, bv, cv) in ((2, 1, -1), (-2, -1, 1)),
            z in (0.4+0.3im, -1.3-0.7im), h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(x => w, a => av, b => bv, c => cv) :
                Risch.term_value(SymEngine.subs(F, a => av, b => bv, c => cv), "x", w)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv, c => cv)))
            @test isapprox((value(z+h)-value(z-h))/(2h), expected; rtol = 5e-5, atol = 2e-6)
        end
        # (numerically: SymEngine has no derivative of erfi, which complex mode writes for Gaussians)
        @test dok(F, f, x)
    end
end

@testset "complex quadratic trigonometric integrals" begin
    ev(e, z, a, b, c) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b), :(c = $c)), e))
    cases = (:(sin(x^2)), :(cos(x^2)), :(x^2*sin(x^2)), :(x^2*cos(x^2)),
             :(sin(a*x^2+b*x+c)), :(cos(a*x^2+b*x+c)),
             :((x+1)*sin(a*x^2+b*x+c)),
             :(1/(x^3+x+1)+sin(a*x^2+b*x+c)))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test dok(F, f, :x)
        @test occursin("erf", string(F))
        for (a, b, c) in ((2.0, 0.3, -0.5), (-1.5, -0.4, 0.2)),
            z in (0.0im, 0.4+0.3im, 0.4-0.3im, -1.3+0.7im, -1.3-0.7im,
                  0.02+1.1im, -0.02-1.1im),
            h in (1e-6, 1e-6im)
            d = (F(:x => z+h, :a => a, :b => b, :c => c) -
                 F(:x => z-h, :a => a, :b => b, :c => c))/(2h)
            @test isapprox(d, ev(f, z, a, b, c); rtol = 5e-5, atol = 2e-6)
        end
    end
    Fsin = @integrate(sin(x^2), x, domain = :complex)
    Fcos = @integrate(cos(x^2), x, domain = :complex)
    for z in (0.0im, 1e-10+0im, 1e-8+1e-8im, 1e-5-2e-5im,
              0.4+0.3im, -1.3+0.7im, 1.999999+0im, 2.000001+0im, 2.0-1.2im)
        zs = Complex{BigFloat}(z)
        s = sum(((-1)^k * zs^(4k+3) / (factorial(big(2k+1))*(4k+3))
                 for k in 0:80); init = 0im)
        c = sum(((-1)^k * zs^(4k+1) / (factorial(big(2k))*(4k+1))
                 for k in 0:80); init = 0im)
        @test isapprox(Fsin(z), ComplexF64(s); rtol = 2e-12, atol = 2e-12)
        @test isapprox(Fcos(z), ComplexF64(c); rtol = 2e-12, atol = 2e-12)
        !iszero(z) && @test isapprox(Fsin(z), ComplexF64(s); rtol = 2e-12, atol = 0)
    end
    F = @integrate(sin(a*x^2+b*x+c), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test_throws Risch.RischError F(:x => 0.4+0.3im, :a => 0, :b => 1, :c => 2)
    @test dok(Risch.rename_parameters(F, :a => :d), :(sin(d*x^2+b*x+c)), :x)
    G = Risch.specialize_parameters(F, :a => -2, :b => 1, :c => -1)
    z, h = 0.4+0.3im, 1e-6im
    @test isapprox((G(z+h)-G(z-h))/(2h), ev(:(sin(a*x^2+b*x+c)), z, -2, 1, -1);
                   rtol = 5e-5, atol = 2e-6)
    @test @integrate(sin(x^2), x, domain = :complex, verify = false) isa Risch.ComplexIntegralWithRootSums
    Base.ScopedValues.with(Risch.CALL_DOMAIN => :complex) do
        T, el = Risch.build_tower(:(sin(x^2)), "x")
        res = Risch.integrate_el(T, 1, el)
        @test length(res.quads) == 2
        for q in res.quads
            @test Risch.check_complex_gaussian(T, q)
            @test !Risch.check_complex_gaussian(T, Risch.SpecialTerm(q.fn, q.c, q.p+one(q.p), q.z, q.A, q.deriv))
            @test !Risch.check_complex_gaussian(T, Risch.SpecialTerm(
                q.fn, q.c, q.p, q.z, q.A, Risch.lq(T, Risch.Q(2), 1)*q.deriv))
        end
    end
    SymEngine.@vars x a b c
    for f in (sin(x^2), cos(x^2), x^2*sin(x^2), sin(a*x^2+b*x+c),
              cos(a*x^2+b*x+c), 1/(x^3+x+1)+sin(a*x^2+b*x+c))
        F = Risch.integrate(f, x; domain = :complex)
        @test dok(F, f, x)
        for (av, bv, cv) in ((2, 1, -1), (-2, -1, 1)),
            z in (0.4+0.3im, -1.3-0.7im), h in (1e-6, 1e-6im)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv, c => cv)))
            @test isapprox((F(x => z+h, a => av, b => bv, c => cv) -
                            F(x => z-h, a => av, b => bv, c => cv))/(2h),
                           expected; rtol = 5e-5, atol = 2e-6)
        end
    end
    F = Risch.integrate(sin(a*x^2+b*x+c), x; domain = :complex)
end

@testset "complex exponential integrals and dilogarithms" begin
    ev(e, z, a, b, c) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b), :(c = $c)), e))
    cases = (:(exp(x)/x), :(exp(x^2)/x), :(exp(a*x+b)/(x-c)),
             :(sin(x)/x), :(cos(x)/x),
             :(1/log(x)), :(1/(log(a*x)+b)), :(log(x)/(x+1)),
             :(log(x)/(x-2)), :(log(a*x+b)/(x-c)),
             :(1/(x^3+x+1) + log(a*x+b)/(x-c)),
             :(1/(x^3+x+1) - exp(a*x+b)/(x-c)))
    points = (-2.4+0.03im, -2.4-0.03im, -0.5+0.03im, -0.5-0.03im,
              0.5+0.03im, 0.5-0.03im, 2.4+0.03im, 2.4-0.03im,
              0.03+1.1im, -0.03+1.1im, 0.03-1.1im, -0.03-1.1im)
    for f in cases
        F = @integrate($f, x, domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test dok(F, f, :x)
        for (a, b, c) in ((2.0, 0.7, 0.3), (-1.5, -0.4, -0.7)),
            z in points, h in (1e-6, 1e-6im)
            d = (F(:x => z+h, :a => a, :b => b, :c => c) -
                 F(:x => z-h, :a => a, :b => b, :c => c))/(2h)
            @test isapprox(d, ev(f, z, a, b, c); rtol = 5e-5, atol = 2e-6)
        end
    end
    for z in (0.7+0im, 0.7+0.03im, 0.7-0.03im, -0.7+0.03im, -0.7-0.03im)
        series = sum(z^k / (k * factorial(big(k))) for k in 1:80)
        expected = Base.MathConstants.eulergamma + log(z) + series
        @test isapprox(Risch.complex_ei(z), expected; rtol = 1e-12, atol = 1e-12)
    end
    @test_throws Risch.RischError Risch.complex_ei(0.0im)
    ei_answer = @integrate(exp(x)/x, x, domain = :complex)
    @test occursin("expinti(", string(ei_answer))
    @test !occursin("Ei(", string(ei_answer))
    for x in (-0.1, -1.0, -20.0), side in (-1.0, 1.0)
        z = complex(x, copysign(0.0, side))
        value = ei_answer(z)
        @test isapprox(value, Risch.complex_ei(z); rtol = 1e-14)
        @test isapprox(imag(value), side * π; rtol = 1e-14)
        @test isapprox(value, ei_answer(complex(x, side * 1e-10)); atol = 2e-9)
    end
    dilog_answer = @integrate(log(x)/(x+1), x, domain = :complex)
    @test occursin("li2(", string(dilog_answer))
    @test !occursin("Li2(", string(dilog_answer))
    for f in (:(exp(x)/x), :(1/log(x)))
        T, el = Risch.build_tower(f, "x")
        q = only(Risch.integrate_el(T, 1, el).quads)
        @test Risch.check_complex_ei(T, q)
        bad = Risch.SpecialTerm(q.fn, q.c, q.p + 1, q.z, q.A, q.deriv)
        @test !Risch.check_complex_ei(T, bad)
        bad = Risch.SpecialTerm(q.fn, q.c, q.p, q.z, q.A, Risch.lq(T, Risch.Q(2), 1)*q.deriv)
        @test !Risch.check_complex_ei(T, bad)
    end
    T, el = Risch.build_tower(:(log(x)/(x+1)), "x")
    q = only(Risch.integrate_el(T, 1, el).quads)
    @test Risch.check_complex_dilog(T, q)
    @test !Risch.check_complex_dilog(T, Risch.DilogTerm(q.ρ, q.a, q.b+1, q.c, q.deriv))
    @test !Risch.check_complex_dilog(T, Risch.DilogTerm(q.ρ, q.a, q.b, q.c+1, q.deriv))
    @test @integrate(exp(x)/x, x, domain = :complex, verify = false) isa Risch.ComplexIntegralWithRootSums
    F = @integrate(exp(a*x+b)/(x-c), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test dok(Risch.rename_parameters(F, :a => :d), :(exp(d*x+b)/(x-c)), :x)
    F = @integrate(log(a*x+b)/(x-c), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 1, :b => 1, :c => -1)
    @test_throws Risch.RischError F(:x => 0.4+0.3im, :a => 1, :b => 1, :c => -1)
    for (a, b, c) in ((2, 1, 0), (-2, -1, 0))
        G = Risch.specialize_parameters(F, :a => a, :b => b, :c => c)
        z, h = 0.4+0.3im, 1e-6im
        @test isapprox((G(z+h)-G(z-h))/(2h), ev(:(log(a*x+b)/(x-c)), z, a, b, c);
                       rtol = 5e-5, atol = 2e-6)
    end
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(log(x)*log(-x)),)
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    for f in (:(log(x^2-1)/(x+2)),)
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(f, :x;
            build = Risch.expr_build, lift = identity, domain = :complex)
    end
    SymEngine.@vars x a b c d
    for f in (exp(x)/x, sin(x)/x, cos(x)/x, 1/log(x), log(x)/(x+1), exp(a*x+b)/(x-c),
              log(a*x+b)/(x-c), 1/(x^3+x+1)+log(a*x+b)/(x-c))
        F = Risch.integrate(f, x; domain = :complex)
        @test dok(F, f, x)
        for (av, bv, cv) in ((2, 1, 0), (-2, -1, 0)),
            z in (-1.5+0.03im, -1.5-0.03im, 0.5+0.03im, 0.5-0.03im),
            h in (1e-6, 1e-6im)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv, c => cv)))
            @test isapprox((F(x => z+h, a => av, b => bv, c => cv) -
                            F(x => z-h, a => av, b => bv, c => cv))/(2h), expected;
                           rtol = 5e-5, atol = 2e-6)
        end
        if occursin("a", string(f))
        end
    end
end

@testset "complex sine integral" begin
    function si_series(z)
        setprecision(256) do
            w = Complex{BigFloat}(z)
            term = total = w
            for k in 0:249
                term *= -w^2 * (2k + 1) / ((2k + 2) * (2k + 3)^2)
                total += term
            end
            ComplexF64(total)
        end
    end
    points = (0im, 1e-14 + 2e-14im, 2+3im, -2+3im, 2-3im, -2-3im,
              0+8im, 0-8im, 0+10im, 0-10im, 1e-10+10im, -1e-10+10im,
              1e-10-10im, -1e-10-10im, 10+1e-10im, -10+1e-10im,
              12+13im, -12-13im, 30+0im, -30+0im)
    for z in points
        @test isapprox(Risch.complex_sinint(ComplexF64(z)), si_series(z);
                       rtol = 3e-12, atol = 2e-12)
    end
    F = @integrate(sin(x)/x, x, domain = :complex)
    @test occursin("sinint(", string(F))
    @test !occursin("expinti(", string(F))
    @test F(0) == 0
    for z in points
        @test isapprox(F(z), si_series(z); rtol = 3e-12, atol = 2e-12)
    end
    F = @integrate(2*sin(a*x)/x, x, domain = :complex)
    @test occursin("sinint(", string(F))
    @test dok(Risch.rename_parameters(F, :a => :b), :(2*sin(b*x)/x), :x)
    for a in (-2, 0, 3)
        G = Risch.specialize_parameters(F, :a => a)
        @test isapprox(G(0.3+0.7im), 2si_series(a*(0.3+0.7im)); rtol = 1e-12)
        @test isapprox(F(:x => 0.3+0.7im, :a => a), G(0.3+0.7im); rtol = 1e-12)
    end
    for f in (:(cos(x)/x), :(sin(x)/(x-1)), :(sin(x)/x^2))
        F = @integrate($f, x, domain = :complex)
        @test !occursin("sinint(", string(F))
    end
    @test occursin("expinti(", string(@integrate(sin(x)/(x-1), x, domain = :complex)))
    F = @integrate(sin(x)/x + 1/(x^3+x+1), x, domain = :complex)
    @test occursin("sinint(", string(F))
    @test any(rs -> rs isa Union{Risch.ComplexRationalPoleRootSum,Risch.ComplexTowerRootSum}, F.rootsums)

    SymEngine.@vars x a b
    F = Risch.integrate(sin(a*x)/x, x; domain = :complex)
    @test occursin("sinint(", string(F))
    @test dok(F, sin(a*x)/x, x)
end

@testset "complex cosine integral" begin
    function ci_series(z)
        setprecision(256) do
            w = Complex{BigFloat}(z)
            term = total = -w^2 / 4
            for k in 1:249
                term *= -w^2 * (2k) / ((2k + 1) * (2k + 2)^2)
                total += term
            end
            ComplexF64(BigFloat(Base.MathConstants.eulergamma) + log(w) + total)
        end
    end
    points = (1e-14+2e-14im, 2+3im, -2+3im, 2-3im, -2-3im,
              0+8im, 0-8im, 0+10im, 0-10im, 1e-10+10im, -1e-10+10im,
              1e-10-10im, -1e-10-10im, 10+1e-10im, -10+1e-10im,
              -10-1e-10im, 12+13im, -12-13im, 30+0im, -30+0im, -30-0.0im)
    for z in points
        @test isapprox(Risch.complex_cosint(ComplexF64(z)), ci_series(z);
                       rtol = 3e-12, atol = 2e-12)
    end
    @test_throws Risch.RischError Risch.complex_cosint(0.0im)
    F = @integrate(cos(x)/x, x, domain = :complex)
    @test occursin("cosint(", string(F))
    @test !occursin("expinti(", string(F))
    @test dok(F, :(cos(x)/x), :x)
    @test_throws Risch.RischError F(0)
    for z in points
        @test isapprox(F(z), ci_series(z); rtol = 3e-12, atol = 2e-12)
    end
    function ci_large_reference(z)
        setprecision(256) do
            w = Complex{BigFloat}(z)
            left = real(w) < 0
            u = left ? -w : w
            a = b = one(u)
            suma = sumb = one(u)
            for k in 1:10
                a *= -(2k) * (2k - 1) / u^2
                b *= -(2k + 1) * (2k) / u^2
                suma += a
                sumb += b
            end
            value = sin(u) / u * suma - cos(u) / u^2 * sumb
            left && (value += (signbit(imag(w)) ? -big(π) : big(π)) * im)
            ComplexF64(value)
        end
    end
    for x in (1e4, 1e8, 1e12, 1e15), y in (-1.0, -1e-8, 1e-8, 1.0)
        z = complex(x, y)
        expected = ci_large_reference(z)
        actual = F(z)
        @test isapprox(real(actual), real(expected); rtol = 1e-11, atol = 0)
        @test isapprox(imag(actual), imag(expected); rtol = 1e-7, atol = 0)
        @test isapprox(F(-z), ci_large_reference(-z); rtol = 1e-12, atol = 1e-25)
    end
    @test isapprox(F(-2+1e-10im) - F(-2-1e-10im), 2π*im; atol = 2e-10)
    for z in (0.4+0.3im, -0.4+0.3im, -0.4-0.3im, 0+10im, 0-10im), h in (1e-6, 1e-6im)
        @test isapprox((F(z+h)-F(z-h))/(2h), cos(z)/z; rtol = 1e-6, atol = 1e-7)
    end
    F = @integrate(2*cos(a*x)/x, x, domain = :complex)
    @test occursin("cosint(", string(F))
    @test dok(Risch.rename_parameters(F, :a => :b), :(2*cos(b*x)/x), :x)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test_throws Risch.RischError F(:x => 0.3+0.7im, :a => 0)
    for a in (-2, 3)
        G = Risch.specialize_parameters(F, :a => a)
        @test isapprox(G(0.3+0.7im), 2ci_series(a*(0.3+0.7im)); rtol = 1e-12)
        @test isapprox(F(:x => 0.3+0.7im, :a => a), G(0.3+0.7im); rtol = 1e-12)
    end
    @test occursin("cosint(", string(@integrate(sin(x)/x^2, x, domain = :complex)))
    @test !occursin("cosint(", string(@integrate(cos(x)/(x-1), x, domain = :complex)))
    F = @integrate(cos(x)/x + 1/(x^3+x+1), x, domain = :complex)
    @test occursin("cosint(", string(F))
    @test any(rs -> rs isa Union{Risch.ComplexRationalPoleRootSum,Risch.ComplexTowerRootSum}, F.rootsums)

    SymEngine.@vars x a b
    F = Risch.integrate(cos(a*x)/x, x; domain = :complex)
    @test occursin("cosint(", string(F))
    @test dok(F, cos(a*x)/x, x)
end

@testset "complex RootSum symbolic differentiation" begin
    for f in (:(1 / (x^3 + x + 1)),
              :(1 / ((x^3 + a) * sqrt(x^2 + b))),
              :(sqrt((a*x + b)^2) / (x^3 + x + 1)))
        F = @integrate($f, x, domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test dok(F, f, :x)
        @test_throws Risch.RischNotImplemented Risch.integrate(F, :x; domain = :complex)
        @test_throws Risch.RischNotImplemented Risch.integrate(F, :a)
    end
    f = :(1 / (x^3 + x + 1))
    F = @integrate($f, x, domain = :complex)
    @test dok(F, f, :x)
    f.args[2] = 9
    @test dok(F, :(1 / (x^3 + x + 1)), :x)
    SymEngine.@vars x a b
    for f in (1 / (x^3 + x + 1), 1 / ((x^3 + a) * sqrt(x^2 + b)),
              sqrt((a*x + b)^2) / (x^3 + x + 1))
        F = Risch.integrate(f, x; domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test dok(F, f, x)
        @test dok(F, f, :x)
    end
    @test_throws Risch.RischNotImplemented @integrate(1 / (x^3 + x + 1), x, y, domain = :complex)
end

@testset "complex RootSum parameter renaming" begin
    originals = (:(1 / ((x^3 + a*x + b)^2)),
                 :(1 / ((x^3 + a) * sqrt(x^2 + b))),
                 :(sqrt((a*x + b)^2) / (x^3 + x + 1)))
    renamed = (:(1 / ((x^3 + u*x + v)^2)),
               :(1 / ((x^3 + u) * sqrt(x^2 + v))),
               :(sqrt((u*x + v)^2) / (x^3 + x + 1)))
    for (f, expected) in zip(originals, renamed)
        F = @integrate($f, x, domain = :complex)
        G = Risch.rename_parameters(F, :a => :u, :b => :v)
        @test dok(G, expected, :x)
        @test !Risch.has_leaf(G.integrand, "a")
        for z in (0.4 + 0.3im, -1.3 - 0.7im)
            @test isapprox(G(:x => z, :u => 2.0, :v => 3.0),
                           F(:x => z, :a => 2.0, :b => 3.0); rtol = 1e-12, atol = 1e-12)
        end
        swap = Risch.rename_parameters(F, :a => :b, :b => :a)
        @test isapprox(swap(:x => 0.4 + 0.3im, :a => 3.0, :b => 2.0),
                       F(:x => 0.4 + 0.3im, :a => 2.0, :b => 3.0); rtol = 1e-12, atol = 1e-12)
        @test_throws ArgumentError Risch.rename_parameters(F, :a => :b)
        @test_throws ArgumentError Risch.rename_parameters(F, :a => :x)
        @test_throws ArgumentError Risch.rename_parameters(F, :x => :u)
        @test_throws ArgumentError Risch.rename_parameters(F, :a => 2)
        @test_throws ArgumentError Risch.rename_parameters(F, :a => :u, :b => :u)
        @test_throws ArgumentError Risch.rename_parameters(F, :a => :pi)
        @test_throws ArgumentError Risch.rename_parameters(F, :a => :+)
    end
end

@testset "complex RootSum parameter specialization" begin
    for f in (:(1 / ((x^3 + a*x + b)^2)),
              :(1 / ((x^3 + a) * sqrt(x^2 + b))),
              :(sqrt((a*x + b)^2) / (x^3 + x + 1)))
        F = @integrate($f, x, domain = :complex)
        G = Risch.specialize_parameters(F, :a => 2, :b => 3)
        partial = Risch.specialize_parameters(F, :a => 2)
        for z in (0.4 + 0.3im, -1.3 - 0.7im)
            expected = F(:x => z, :a => 2, :b => 3)
            @test isapprox(G(z), expected; rtol = 1e-12, atol = 1e-12)
            @test isapprox(partial(:x => z, :b => 3), expected; rtol = 1e-12, atol = 1e-12)
        end
        @test !Risch.has_leaf(G.integrand, "a")
        @test !Risch.has_leaf(G.integrand, "b")
        @test_throws ArgumentError Risch.specialize_parameters(F, :a => 2.0)
        @test_throws ArgumentError Risch.specialize_parameters(F, :x => 1)
        @test_throws ArgumentError Risch.specialize_parameters(F, :a => 2, :a => 3)
    end
    F = @integrate(1 / ((x^3 + a) * sqrt(x^2 + b)), x, domain = :complex)
    partial = Risch.specialize_parameters(F, :a => 2)
    @test_throws ArgumentError Risch.specialize_parameters(Risch.specialize_parameters(F, :a => 1), :b => -1)
    @test isapprox(Risch.specialize_parameters(partial, :b => 3)(0.4 + 0.3im),
                   Risch.specialize_parameters(F, :a => 2, :b => 3)(0.4 + 0.3im); rtol = 1e-12)
    renamed = Risch.rename_parameters(partial, :b => :c)
    @test isapprox(Risch.specialize_parameters(renamed, :c => 3)(0.4 + 0.3im),
                   F(:x => 0.4 + 0.3im, :a => 2, :b => 3); rtol = 1e-12)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 0)
    @test_throws ArgumentError Risch.specialize_parameters(F, :a => 1, :b => -1)
    @test_throws ArgumentError Risch.specialize_parameters(F, :b => 0)
    P = @integrate(1 / (x^3 + a*x + b), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(P, :a => -3, :b => 2)
    R = @integrate(sqrt((a*x + b)^2) / (x^3 + x + 1), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(R, :a => 0)
end

@testset "complex quadratic square roots" begin
    cases = (:(sqrt(-1 - x^2)), :(1 / sqrt(-1 - x^2)), :(sqrt(x^2 + 1)),
             :(1 / sqrt(x^2 + 1)), :(sqrt(2x^2 + 3x - 1)),
             :(1 / sqrt(-2x^2 + 3x + 1)), :(sqrt((1//2)*x^2 + x + 1)),
             :(1 / sqrt((-1//2)*x^2 + x + 1)), :(a * sqrt(3x^2 - 2x - 1) / b),
             :(a / sqrt(3x^2 - 2x - 1)))
    ev(e, z, av, bv) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $av), :(b = $bv)), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for (av, bv) in ((2.0, 3.0), (-2.0, -3.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im,
                  1.8 + 0.0001im, 1.8 - 0.0001im, -1.8 + 0.0001im, -1.8 - 0.0001im)
            h = 1e-6
            d = (ev(F, z + h, av, bv) - ev(F, z - h, av, bv)) / (2h)
            @test isapprox(d, ev(f, z, av, bv); rtol = 2e-5, atol = 1e-6)
            di = (ev(F, z + im*h, av, bv) - ev(F, z - im*h, av, bv)) / (2im*h)
            @test isapprox(di, ev(f, z, av, bv); rtol = 2e-5, atol = 1e-6)
        end
    end
    # (since 2026-12-08: real mode's ₂F₁ answer, as a ComplexRealRootSum, with ₂F₁ answers on)
    let hyp = Risch.HYP_ANSWERS[]
        Risch.HYP_ANSWERS[] = true
        try
            @test dok(Risch.risch_integrate(:(sqrt(x^3 + 1)), :x; build = Risch.expr_build, lift = identity,
                                            domain = :complex), :(sqrt(x^3 + 1)), :x)
        finally
            Risch.HYP_ANSWERS[] = hyp
        end
    end
end

@testset "complex quadratic radicals with real parameters" begin
    cases = (:(sqrt(a*x^2 + b*x + c)), :(1 / sqrt(a*x^2 + b*x + c)),
             :(sqrt(x^2 + a)), :(1 / sqrt(x^2 + a)),
             :(b * sqrt(a*x^2 + b*x + c) / c), :(b / sqrt(a*x^2 + b*x + c)))
    ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2])), :(c = $(p[3]))), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for p in ((2.0, 1.0, 3.0), (-2.0, 1.0, 3.0), (1.0, 4.0, 1.0),
                  (-1.0, -3.0, -2.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im,
                  1.8 + 0.0001im, 1.8 - 0.0001im)
            h = 1e-6
            for step in (h, im*h)
                d = (ev(F, z + step, p) - ev(F, z - step, p)) / (2step)
                @test isapprox(d, ev(f, z, p); rtol = 2e-5, atol = 1e-6)
            end
        end
    end
    # Specializing to a zero leading coefficient requires a new integration.
    F = @integrate(sqrt(a*x^2 + b*x + c), x, domain = :complex)
    @test !isfinite(ev(F, 0.4 + 0.3im, (0.0, 1.0, 1.0)))
    G = @integrate(sqrt(x + 1), x, domain = :complex)
    @test isapprox((ev(G, 0.4 + 0.3im + 1e-6, (0.0, 1.0, 1.0)) -
                    ev(G, 0.4 + 0.3im - 1e-6, (0.0, 1.0, 1.0))) / 2e-6,
                   sqrt(1.4 + 0.3im); rtol = 1e-6)
end

@testset "complex repeated-root quadratics" begin
    cases = (:(sqrt(x^2)), :(1 / sqrt(x^2)), :(sqrt(-(x + 1)^2)),
             :(1 / sqrt(-(x + 1)^2)), :(sqrt((a*x + b)^2)),
             :(1 / sqrt((a*x + b)^2)), :(b * sqrt(-2*(a*x + b)^2)),
             :(b / sqrt(-2*(a*x + b)^2)))
    ev(e, z, av, bv) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $av), :(b = $bv)), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for (av, bv) in ((2.0, 1.0), (-2.0, 1.0), (2.0, -1.0), (-2.0, -1.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im,
                  1.8 + 0.0001im, 1.8 - 0.0001im, -1.8 + 0.0001im, -1.8 - 0.0001im)
            for h in (1e-6, 1e-6im)
                d = (ev(F, z + h, av, bv) - ev(F, z - h, av, bv)) / (2h)
                @test isapprox(d, ev(f, z, av, bv); rtol = 2e-5, atol = 1e-6)
            end
        end
    end
end

@testset "polynomial multiples of complex quadratic radicals" begin
    cases = (:(x * sqrt(x^2 + 1)), :(x / sqrt(x^2 + 1)),
             :((x + 2) * sqrt(-1 - x^2)), :((x + 2) / sqrt(-1 - x^2)),
             :((x^3 + a*x + 1) * sqrt(a*x^2 + b*x + c)),
             :((x^3 + a*x + 1) / sqrt(a*x^2 + b*x + c)),
             :((x^2 + b*x + c) * sqrt((a*x + b)^2)),
             :((x^2 + b*x + c) / sqrt((a*x + b)^2)),
             :(-a * sqrt(x^2 + a)), :(-a / sqrt(x^2 + a)),
             :(x / ((a*x^2 + b*x + c)^(-1//2))))
    ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2])), :(c = $(p[3]))), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for p in ((2.0, 1.0, 3.0), (-2.0, 1.0, 3.0), (1.0, 4.0, 1.0),
                  (-1.0, -3.0, -2.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im,
                  1.8 + 0.0001im, 1.8 - 0.0001im)
            for h in (1e-6, 1e-6im)
                d = (ev(F, z + h, p) - ev(F, z - h, p)) / (2h)
                @test isapprox(d, ev(f, z, p); rtol = 5e-5, atol = 2e-6)
            end
        end
    end
    let hyp = Risch.HYP_ANSWERS[]
        Risch.HYP_ANSWERS[] = true
        try
            @test dok(Risch.risch_integrate(:(x * sqrt(x^3 + 1)), :x; build = Risch.expr_build, lift = identity,
                                            domain = :complex), :(x * sqrt(x^3 + 1)), :x)
        finally
            Risch.HYP_ANSWERS[] = hyp
        end
    end
    # (real mode's NotElementary for a parameter-free integrand the complex routes refuse, since 2026-12-11)
    for f in (:(sqrt(x^2 + 1) * sqrt(x^2 + 2)),)
        @test_throws Risch.NotElementary Risch.risch_integrate(
            f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    end
end

@testset "rational multiples of complex quadratic radicals" begin
    cases = (:(sqrt(x^2 + 1) / x), :(1 / (x * sqrt(x^2 + 1))),
             :(sqrt(x^2 - 1) / x), :(1 / (x * sqrt(x^2 - 1))),
             :((x + 2) * sqrt(a*x^2 + b*x + c) / (x - 3)^2),
             :((x + 2) / ((x - 3)^2 * sqrt(a*x^2 + b*x + c))),
             :(1 / ((a*x + b) * sqrt(x^2 + c))),
             :(1 / ((x - 1) * sqrt(x^2 - 1))),
             :(sqrt(x^2 - 1) / (x - 1)^2),
             :(sqrt(x^2 + 1) / (x^2 + 1)^2),
             :(1 / ((x^2 + 1) * sqrt(x^2 + 1))))
    ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2])), :(c = $(p[3]))), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for p in ((2.0, 1.0, 3.0), (-2.0, 1.0, 3.0), (1.0, 4.0, 1.0),
                  (-1.0, -3.0, -2.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im,
                  1.8 + 0.0001im, 1.8 - 0.0001im)
            for h in (1e-6, 1e-6im)
                d = (ev(F, z + h, p) - ev(F, z - h, p)) / (2h)
                @test isapprox(d, ev(f, z, p); rtol = 5e-5, atol = 2e-6)
            end
        end
    end
end

@testset "multiple linear poles of complex quadratic radicals" begin
    cases = (:(1 / ((x - 1) * (x - 2) * sqrt(x^2 + 1))),
             :(sqrt(x^2 - 1) / ((x - 2)^2 * (x + 2))),
             :((x + 2) / ((x - 1) * (x + 1) * (x - 3) * sqrt(x^2 + 2))),
             :(1 / ((x - a) * (x - b) * sqrt(x^2 + c))),
             :(sqrt(x^2 + c) / ((x - a)^2 * (x - b))))
    ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2])), :(c = $(p[3]))), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for p in ((2.0, 1.0, 3.0), (-2.0, 1.0, 3.0), (1.0, 4.0, -2.0),
                  (-1.0, -3.0, -2.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im,
                  1.8 + 0.0001im, 1.8 - 0.0001im)
            for h in (1e-6, 1e-6im)
                d = (ev(F, z + h, p) - ev(F, z - h, p)) / (2h)
                @test isapprox(d, ev(f, z, p); rtol = 5e-5, atol = 2e-6)
            end
        end
    end
end

@testset "rational multiples of repeated-root complex radicals" begin
    # (the complex routes themselves: real mode answers some of these without a RootSum)
    Risch.REAL_FIRST[] = false
    try
        cases = (:(sqrt((x + 1)^2) / x), :(1 / (x * sqrt((x + 1)^2))),
                 :(sqrt((a*x + b)^2) / (x^2 + 1)),
                 :(1 / ((x^2 + 1) * sqrt((a*x + b)^2))),
                 :(sqrt(-(a*x + b)^2) / (x - 3)^2))
        ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
            Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2]))), e))
        for f in cases
            F = @integrate($f, x, domain = :complex)
            @test F isa Risch.ComplexIntegralWithRootSums
            for p in ((2.0, 1.0), (-2.0, 1.0), (2.0, -1.0), (-2.0, -1.0)),
                z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
                for h in (1e-6, 1e-6im)
                    value(w) = F(:x => w, :a => p[1], :b => p[2])
                    d = (value(z + h) - value(z - h)) / (2h)
                    @test isapprox(d, ev(f, z, p); rtol = 5e-5, atol = 2e-6)
                end
            end
        end
    finally
        Risch.REAL_FIRST[] = true
    end
end

@testset "complex quadratic pole root sums" begin
    # (the complex routes themselves: real mode answers some of these without a RootSum)
    Risch.REAL_FIRST[] = false
    try
        cases = (:(1 / ((x^2 + 2) * sqrt(x^2 + 1))),
                 :(sqrt(x^2 - 1) / (x^2 + 2)^2),
                 :(1 / ((x^3 + x + 1) * sqrt(x^2 + 2))),
                 :(1 / ((x^2 + 2) * (x - 1) * sqrt(x^2 + 1))),
                 :(1 / ((x^2 + a) * sqrt(x^2 + b))),
                 :((x + 1) * sqrt(a*x^2 + b*x + c) / (x^2 + 2)^2))
        ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
            Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2])), :(c = $(p[3]))), e))
        for f in cases
            F = @integrate($f, x, domain = :complex)
            @test F isa Risch.ComplexIntegralWithRootSums
            for p in ((2.0, 3.0, 1.0), (-2.0, 3.0, 1.0),
                      (1.0, -3.0, -2.0), (-1.0, -3.0, -2.0)),
                z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
                for h in (1e-6, 1e-6im)
                    value(w) = F(:x => w, :a => p[1], :b => p[2], :c => p[3])
                    d = (value(z + h) - value(z - h)) / (2h)
                    @test isapprox(d, ev(f, z, p); rtol = 5e-5, atol = 2e-6)
                end
            end
        end
        F = @integrate(1 / ((x^2 + 2) * sqrt(x^2 + 1)), x, domain = :complex)
        @test F(0.4 + 0.3im) == F(:x => 0.4 + 0.3im)
        @test_throws ArgumentError F(:x => 0.4im, :a => im)
        @test_throws ArgumentError F(:x => 0.4im, :a => 1, :a => 2)
        @test_throws Risch.RischError (@integrate(1 / ((x^2 + a) * sqrt(x^2 + b)),
                                                  x, domain = :complex))(:x => 0.4im, :a => 2, :b => 2)
        @test_throws Risch.RischError (@integrate(1 / ((x^2 + a) * sqrt(x^2 + b)),
                                                  x, domain = :complex))(:x => 0.4im, :a => 0, :b => 2)
    finally
        Risch.REAL_FIRST[] = true
    end
end

@testset "complex affine rational powers" begin
    cases = (:(sqrt(a + b*x)), :(1 / sqrt(a + b*x)), :((a + b*x)^(5//3)),
             :((a + b*x)^(-7//4)), :(a * sqrt(a + b*x) / b), :(-(1 / sqrt(a + b*x))))
    ev(e, z, av, bv) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $av), :(b = $bv)), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for (av, bv) in ((2.0, 3.0), (-2.0, 3.0), (2.0, -3.0), (-2.0, -3.0)),
            z in (-2.1 + 0.0001im, -2.1 - 0.0001im, 0.4 + 0.3im, 0.4 - 0.3im, 1.7 + 0.8im)
            h = 1e-6
            d = (ev(F, z + h, av, bv) - ev(F, z - h, av, bv)) / (2h)
            @test isapprox(d, ev(f, z, av, bv); rtol = 2e-5, atol = 1e-6)
        end
    end
    F = @integrate(sqrt(a + x - x), x, domain = :complex)
    @test isapprox((ev(F, 0.4 + 0.3im + 1e-6, 2.0, 1.0) -
                    ev(F, 0.4 + 0.3im - 1e-6, 2.0, 1.0)) / 2e-6, sqrt(2); rtol = 1e-6)
    # (answered since 2026-12-07: real mode's answer, checked in complex mode)
    for f in (:(sqrt(x) * sqrt(x + 1)), :(x^a))
        @test dok(Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex), f, :x)
    end
    # (real mode's NotElementary for a parameter-free integrand the complex routes refuse, since 2026-12-11)
    @test_throws Risch.NotElementary Risch.risch_integrate(
        :(sqrt(sin(x))), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    for f in (:(cbrt(x)),)
        @test_throws Risch.RischNotImplemented Risch.risch_integrate(
            f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    end
    @test string(@integrate(sqrt(x), x, domain = :complex, verify = false)) ==
          string(@integrate(sqrt(x), x, domain = :complex))
end

@testset "polynomial multiples of complex affine powers" begin
    ev(e, z, a, b) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $a), :(b = $b)), e))
    cases = (:(x*sqrt(1+3*x)), :(x^2*sqrt(1+x)), :(x/sqrt(2-3*x)),
             :(x*(x-1)^(1//3)), :(x*(1+x)^(1//4)), :((x^3+2*x-1)*(a+b*x)^(2//3)),
             :((x^2+1)/(a+b*x)^(3//4)), :(-(x^2*sqrt(a+b*x))),
             :(1/(x^3+x+1)+x*sqrt(a+b*x)))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        F isa Risch.ComplexIntegralWithRootSums && @test dok(F, f, :x)
        for (a, b) in ((2.0, 3.0), (-2.0, 3.0), (2.0, -3.0), (-2.0, -3.0)),
            z in (-2.1+0.0001im, -2.1-0.0001im, 0.4+0.3im, 0.4-0.3im, 1.7+0.8im),
            h in (1e-6, 1e-6im)
            value(w) = F isa Risch.ComplexIntegralWithRootSums ?
                F(:x => w, :a => a, :b => b) : ev(F, w, a, b)
            @test isapprox((value(z+h)-value(z-h))/(2h), ev(f, z, a, b);
                           rtol = 5e-5, atol = 2e-6)
        end
    end
    F = @integrate(1/(x^3+x+1)+x*sqrt(a+b*x), x, domain = :complex)
    @test_throws ArgumentError Risch.specialize_parameters(F, :b => 0)
    G = Risch.specialize_parameters(F, :a => -2, :b => 3)
    @test dok(G, :(1/(x^3+x+1)+x*sqrt(-2+3*x)), :x)
    @test dok(@integrate(x*sqrt(x)/(x+1), x, domain = :complex), :(x*sqrt(x)/(x+1)), :x)
    @test_throws Risch.RischNotImplemented @integrate(x*cbrt(x), x, domain = :complex)
    @test @integrate(x*sqrt(x+1), x, domain = :complex, verify = false) isa Expr

    SymEngine.@vars x a b z t
    for (f, v) in ((x*sqrt(1+3*x), x), (x^2*sqrt(1+x), x),
                   (x/sqrt(2-3*x), x), (z*(z-1)^(1//3), z),
                   (t*(1+t)^(1//4), t), ((x^3+2*x-1)*(a+b*x)^(2//3), x),
                   (1/(x^3+x+1)+x*sqrt(a+b*x), x))
        F = Risch.integrate(f, v; domain = :complex)
        for (av, bv) in ((2, 3), (-2, -3)),
            w in (-2.1+0.0001im, -2.1-0.0001im, 0.4+0.3im, 0.4-0.3im),
            h in (1e-6, 1e-6im)
            value(q) = F isa Risch.ComplexIntegralWithRootSums ?
                F(v => q, a => av, b => bv) :
                Risch.term_value(SymEngine.subs(F, a => av, b => bv), string(v), q)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, v => w, a => av, b => bv)))
            @test isapprox((value(w+h)-value(w-h))/(2h), expected; rtol = 5e-5, atol = 2e-6)
        end
    end
    F = Risch.integrate(1/(x^3+x+1)+x*sqrt(a+b*x), x; domain = :complex)
end

@testset "complex quadratic residues with real parameters" begin
    cases = (:(1 / (x^2 + a)), :((x + 1) / (a * x^2 + b * x + c)),
             :(1 / (x^2 + a)^2), :((x + 2) / ((x^2 + a) * (x - 3))))
    ev(e, z, p) = Core.eval(@__MODULE__, Expr(:let,
        Expr(:block, :(x = $z), :(a = $(p[1])), :(b = $(p[2])), :(c = $(p[3]))), e))
    for f in cases
        F = @integrate($f, x, domain = :complex)
        for p in ((2.0, 1.0, 3.0), (-2.0, 1.0, 3.0), (1.0, 4.0, 1.0),
                  (-1.0, -3.0, -2.0)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            h = 1e-6
            d = (ev(F, z + h, p) - ev(F, z - h, p)) / (2h)
            @test isapprox(d, ev(f, z, p); rtol = 1e-5, atol = 1e-6)
        end
    end
end

@testset "complex integration with SymEngine terms" begin
    SymEngine.@vars x a b c
    @test Risch.leaf_gaussian(SymEngine.Basic(-im)) == -im
    @test Risch.term_value(SymEngine.Basic(-im), "x", 0) == -im
    for f in (1 / (1 + x^2), 1 / (x - a), 1 / (x^2 + a))
        F = Risch.integrate(f, x; domain = :complex)
        dF = SymEngine.diff(F, x)
        for av in (-2, 3), z in (0.4 + 0.3im, 0.4 - 0.3im)
            ff, FF = SymEngine.subs(f, a => av), SymEngine.subs(F, a => av)
            ev = Risch.numeric_evaluator("x", ff, FF)
            h = 1e-6
            @test isapprox((ev(FF, z + h) - ev(FF, z - h)) / (2h), ev(ff, z); rtol = 1e-5)
            actual = ComplexF64(SymEngine.N(SymEngine.subs(dF, x => z, a => av)))
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av)))
            @test isapprox(actual, expected; rtol = 1e-10)
        end
    end
    for f in (sqrt(a + b*x), 1 / sqrt(a + b*x), (a + b*x)^(SymEngine.Basic(2) / 3))
        F = Risch.integrate(f, x; domain = :complex)
        dF = SymEngine.diff(F, x)
        for (av, bv) in ((2, 3), (-2, 3), (2, -3), (-2, -3)), z in (-1.5 + 0.3im, -1.5 - 0.3im)
            actual = ComplexF64(SymEngine.N(SymEngine.subs(dF, x => z, a => av, b => bv)))
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv)))
            @test isapprox(actual, expected; rtol = 1e-10)
        end
    end
    for f in (sqrt(-1 - x^2), 1 / sqrt(-1 - x^2), sqrt(2x^2 + 3x - 1),
              a / sqrt(-2x^2 + 3x + 1))
        F = Risch.integrate(f, x; domain = :complex)
        dF = SymEngine.diff(F, x)
        for av in (-2, 3), z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            actual = ComplexF64(SymEngine.N(SymEngine.subs(dF, x => z, a => av)))
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av)))
            @test isapprox(actual, expected; rtol = 1e-10)
        end
    end
    for f in (sqrt(a*x^2 + b*x + c), 1 / sqrt(a*x^2 + b*x + c))
        F = Risch.integrate(f, x; domain = :complex)
        dF = SymEngine.diff(F, x)
        for (av, bv, cv) in ((2, 1, 3), (-2, 1, 3), (1, 4, 1), (-1, -3, -2)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            actual = ComplexF64(SymEngine.N(SymEngine.subs(dF, x => z, a => av, b => bv, c => cv)))
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv, c => cv)))
            @test isapprox(actual, expected; rtol = 1e-10)
        end
    end
    for f in (sqrt(x^2), 1 / sqrt(x^2), sqrt((a*x + b)^2), 1 / sqrt((a*x + b)^2),
              sqrt(-(a*x + b)^2), 1 / sqrt(-(a*x + b)^2))
        F = Risch.integrate(f, x; domain = :complex)
        dF = SymEngine.diff(F, x)
        for (av, bv) in ((2, 1), (-2, 1), (2, -1), (-2, -1)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            actual = ComplexF64(SymEngine.N(SymEngine.subs(dF, x => z, a => av, b => bv)))
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv)))
            @test isapprox(actual, expected; rtol = 1e-10)
        end
    end
    for f in (x*sqrt(a*x^2+b*x+c), x/sqrt(a*x^2+b*x+c),
              (x^2+b*x+c)*sqrt((a*x+b)^2), (x^2+b*x+c)/sqrt((a*x+b)^2),
              -a*sqrt(x^2+a), -a/sqrt(x^2+a))
        F = Risch.integrate(f, x; domain = :complex)
        dF = SymEngine.diff(F, x)
        for (av, bv, cv) in ((2, 1, 3), (-2, 1, 3), (1, 4, 1), (-1, -3, -2)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            actual = ComplexF64(SymEngine.N(SymEngine.subs(dF, x => z, a => av, b => bv, c => cv)))
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv, c => cv)))
            @test isapprox(actual, expected; rtol = 1e-10)
        end
    end
    for f in (sqrt(x^2 + 1)/x, 1/(x*sqrt(x^2 - 1)),
              (x + 2)*sqrt(a*x^2+b*x+c)/(x - 3)^2,
              1/((a*x+b)*sqrt(x^2+c)),
              1/((x-1)*(x-2)*sqrt(x^2+1)),
              1/((x-a)*(x-b)*sqrt(x^2+c)))
        F = Risch.integrate(f, x; domain = :complex)
        dF = SymEngine.diff(F, x)
        for (av, bv, cv) in ((2, 1, 3), (-2, 1, 3), (1, 4, 1), (-1, -3, -2)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            actual = ComplexF64(SymEngine.N(SymEngine.subs(dF, x => z, a => av, b => bv, c => cv)))
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv, c => cv)))
            @test isapprox(actual, expected; rtol = 1e-10)
        end
    end
    for f in (1/((x^3 + a)*sqrt(x^2 + b)), sqrt((a*x + b)^2)/(x^3 + x + 1),
              1/(x^3 + x + 1))
        F = Risch.integrate(f, x; domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums
        for (av, bv) in ((2, 3), (-2, 3), (1, -3)),
            z in (0.4 + 0.3im, 0.4 - 0.3im, -1.3 + 0.7im, -1.3 - 0.7im)
            h = 1e-6
            value(w) = F(x => w, a => av, b => bv)
            d = (value(z + h) - value(z - h)) / (2h)
            expected = ComplexF64(SymEngine.N(SymEngine.subs(f, x => z, a => av, b => bv)))
            @test isapprox(d, expected; rtol = 5e-5, atol = 2e-6)
        end
    end
end

# the answer check of domain = :complex (complex_check.jl): F′ = f as a holomorphic derivative, points near a
# cut of F skipped, a wrong answer refused
@testset "complex answer check" begin
    @test Risch.complex_answer_ok(:(1 / x), :(log(x)), "x")
    @test Risch.complex_answer_ok(:(1 / sqrt(1 - x ^ 2)), :(asin(x)), "x")
    @test Risch.complex_answer_ok(:(exp(x) / x), :(expinti(x)), "x")
    @test Risch.complex_answer_ok(:(a / (x ^ 2 + a ^ 2)), :(atan(x / a)), "x")
    @test !Risch.complex_answer_ok(:(1 / x), :(log(x) + x), "x")
    @test !Risch.complex_answer_ok(:(sin(x)), :(cos(x)), "x")
    @test !Risch.complex_answer_ok(:(1 / (x ^ 2 + a)), :(atan(x / a)), "x")
end

# the tidy pass on Expr answers of domain = :complex (complex_output.jl)
@testset "complex answer tidy pass" begin
    t = Risch.tidy_complex_answer
    @test t(:(x + 0)) == :x
    @test t(:(0 * (x + 0))) == 0
    @test t(:(sqrt(1) * exp(0) * x ^ 1)) == :x
    @test t(:((sqrt(x ^ 2) / sqrt(x ^ 2)) * y)) == :y
    @test t(:((1 / sqrt(1 - x ^ 2)) * sqrt(1 - x ^ 2) * y)) == :y
    @test t(:(sqrt(-1))) == :im
    z0 = 0 + 0im                                        # (the routes' complex zero, a literal)
    @test t(:(sqrt(-1 + $z0))) == :im
    @test t(:(log(-2))) == :(log(2) + im * π)
    @test t(:(sqrt(a + $z0))) == :(sqrt(a + $z0))      # (kept: √a at a < 0)
    @test Core.eval(@__MODULE__, :(let a = -2.0; $(t(:(sqrt(a + $z0)))) end)) ≈ im * sqrt(2)
end


# i in the integrand (constants ℚ(i), ℚ(i)(a, …)): rational functions by Hermite reduction and logarithms over that
# field, no real part taken; not through real mode (which writes ½ log(1 + x²) + i atan x for 1/(x - i))
@testset "complex rational functions with i" begin
    b = Risch.expr_build
    for f in (:(im * a * x), :(1 / (x - a * im)), :(1 / (x - im)), :(x / (x ^ 2 + im)), :(1 / (x ^ 2 + a * im)),
              :((x + im) / (x ^ 2 + a)), :(1 / ((x - im) * (x - a))), :(im / (x ^ 3 + x + 1)),
              :((a + im * b) / (x ^ 2 + 1)), :(x / ((x - im) ^ 2 * (x + a))), :(exp(im * a * x)), :(sqrt(x + im)))
        F = Risch.risch_integrate(f, :x; build = b, lift = identity, domain = :complex)
        @test dok(F, f, :x)
    end
    # (one logarithm, not real mode's ½ log(1 + x²) + i atan x)
    for f in (:(1 / (x - im)), :(1 / (x - a * im)))
        s = string(Risch.risch_integrate(f, :x; build = b, lift = identity, domain = :complex))
        @test startswith(s, "log(") && !occursin("atan", s)
    end
end


# i in square roots of quadratics and in Gaussians (constants ℚ(i), ℚ(i)(a, …))
@testset "complex radicals and Gaussians with i" begin
    for f in (:(1 / sqrt(x ^ 2 + im)), :(sqrt(x ^ 2 + im)), :(sqrt(im * x ^ 2 + 1)), :(x / sqrt(x ^ 2 + a * im)),
              :(1 / ((x - 1) * sqrt(x ^ 2 + im))), :(exp(im * x ^ 2)), :(x ^ 2 * exp(im * a * x ^ 2)),
              :(exp(im * x ^ 2 + x)), :(exp((1 + im) * x ^ 2)), :(sin(im * x)),
              # (a complex parameter as two real ones, a + b i, as the usage notes suggest)
              :(1 / (x - (a + b * im))), :(exp((a + b * im) * x)), :(x / (x ^ 2 + (a + b * im))),
              :(1 / sqrt(x ^ 2 + a + b * im)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test dok(F, f, :x)
    end
end

@testset "complex mode: real mode's answer first" begin
    # (with parameters: checked at every sign pattern, with complex zeros in the branch-cut arguments)
    f = :(1 / ((x^2 + a) * sqrt(x^2 + b)))
    F = @integrate($f, x, domain = :complex)
    @test F isa Expr
    @test dok(F, f, :x)
    @test occursin("(0 + 0im)", string(F))
    ev(e, z, av, bv) = Core.eval(@__MODULE__, Expr(:let, Expr(:block, :(x = $z), :(a = $av), :(b = $bv)), e))
    for (av, bv) in ((2.0, 3.0), (-2.0, 3.0), (2.0, -3.0), (-2.0, -3.0)), z in (0.4 + 0.3im, -1.3 - 0.7im)
        h = 1e-6
        @test isapprox((ev(F, z + h, av, bv) - ev(F, z - h, av, bv)) / (2h), ev(f, z, av, bv); rtol = 1e-4, atol = 1e-6)
    end
    # (off: the complex routes, with their RootSum)
    Risch.REAL_FIRST[] = false
    try
        G = @integrate($f, x, domain = :complex)
        @test G isa Risch.ComplexIntegralWithRootSums
        @test dok(G, f, :x)
    finally
        Risch.REAL_FIRST[] = true
    end
    # (real mode's time inside complex mode is capped: past it the complex routes answer, and the call's own
    # timeout still applies)
    old = Risch.REAL_FIRST_TIME[]
    Risch.REAL_FIRST_TIME[] = 0.0
    try
        @test dok(@integrate($f, x, domain = :complex), f, :x)
    finally
        Risch.REAL_FIRST_TIME[] = old
    end
    @test_throws Risch.TimedOut Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity,
                                                      domain = :complex, timeout = 0.0)
    # (an error inside real mode is no answer: the complex routes decide)
    @test_throws Risch.RischNotImplemented Risch.risch_integrate(:(log(x - x)), :x; build = Risch.expr_build,
                                                                 lift = identity, domain = :complex)
end

@testset "complex mode: real mode's answers with reciprocal inverse functions, and (-b)^(2/3)" begin
    # (acoth, acsch, asec, acsc, asech, acot in real mode's answer: Julia evaluates them at complex arguments, so
    # the answer is checked at every sign pattern like the others; 24 of the 2990 sample's answers)
    for f in (:(x * acoth(a * x)), :(acoth(a * x) / x ^ 5), :(acsch(sqrt(x)) / x ^ 2), :(exp(2 * asech(a * x)) * x ^ 2),
              :((a + b * asec(c * x)) ^ 2 / x ^ 5), :(acoth(x) / (1 - x ^ 2)))
        F = @integrate($f, x, domain = :complex)
        @test F isa Expr
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
    # (the answer without complex zeros where they break the check: Julia's -(b + 0im) is -b - 0.0im, below the cut,
    # where the integrand's (-b)^(2/3) is the conjugate of the answer's (-b + 0im)^(2/3))
    for f in (:((8C + (-b) ^ (2 / 3) * C * x ^ 2) / (-8 + b * x ^ 3)),
              :((-2 * a ^ (2 / 3) * C - (-b) ^ (2 / 3) * C * x ^ 2) / (a + b * x ^ 3)))
        F = @integrate($f, x, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: real mode's answer for integrands with i the complex routes refuse" begin
    # (after the complex routes refuse: real mode over ℚ(i), its answer checked at every sign pattern; 85 of the 2990
    # sample's 102 such refusals, the Rubi family (a + i a tan(e + f x))^(n/2) most of them)
    for f in (:(sin(x) / (im + cot(x))), :(sec(c + d * x) * (a + im * a * tan(c + d * x))),
              :(tan(c + d * x) ^ 3 / sqrt(a + im * a * tan(c + d * x))), :(exp(3 * im * atan(a + b * x)) / x),
              :((sech(x) + im * tanh(x)) ^ 5), :(1 / (a + im * a * tan(c + d * x)) ^ (4 / 3)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
    # (the complex routes first: 1/(x - i) keeps its one logarithm, testset "complex rational functions with i")
    @test startswith(string(Risch.risch_integrate(:(1 / (x - im)), :x; build = Risch.expr_build, lift = identity,
                                                  domain = :complex)), "log(")
end

@testset "complex mode: real mode's answer with erf or erfi after the complex routes refuse" begin
    # (the complex routes write erfi throughout and go first; when they refuse, real mode's answer with erf or erfi,
    # checked at every sign pattern; 49 of the 2990 sample's 52 refusals for erf and erfi alone)
    for f in (:(f ^ (a + b * x + c * x ^ 2) * x ^ 2), :(x / acosh(a * x) ^ (3 / 2)), :((a + b * asinh(c * x)) ^ (3 / 2)),
              :(log(c * (d + e * x)) ^ (1 / 2)), :(erf(a + x)), :(sqrt(atan(a * x)) / (c + a ^ 2 * c * x ^ 2) ^ 2))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test occursin("erf", string(F))
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
    # (a Gaussian the complex routes answer keeps their erfi form)
    F = Risch.risch_integrate(:(exp(-a * x ^ 2)), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test occursin("erfi", string(F)) && !occursin("erf(", string(F))
end

@testset "complex mode: exp(c atanh u), exp(c acoth u) as principal powers after the complex routes refuse" begin
    # (exp(c atanh u) = (1 + u)^(c/2) (1 - u)^(-c/2) for every complex u with principal branches; real mode's form has
    # the sign √((1 - u)²)/(1 - u), which jumps at Re u = 1)
    z = 0.37 + 1.4im
    @test exp(3 * atanh(z)) ≈ (1 + z) ^ (3 / 2) * (1 - z) ^ (-3 / 2)
    @test exp(acoth(z)) ≈ (1 + 1 / z) ^ (1 / 2) * (1 - 1 / z) ^ (-1 / 2)
    @test exp(3im * atan(z)) ≈ (1 + im * z) ^ (3 / 2) * (1 - im * z) ^ (-3 / 2)
    for f in (:(exp(atanh(x))), :(exp(3 * atanh(a * x)) / x ^ 2), :(exp(atanh(a * x)) / (c - a * c * x)),
              :(exp(atanh(a * x)) * (c - a ^ 2 * c * x ^ 2) ^ (3 / 2)), :(exp(acoth(a * x)) * (c - c / (a * x)) ^ (3 / 2)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
    # (real-first answers it now, with step XL's exact σ = √(1 + x) √(1 - x²)/(√(1 - x) (1 + x)), 1 off the cuts)
    F = Risch.risch_integrate(:(exp(atanh(x))), :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test occursin("asin(x)", string(F)) && Risch.complex_answer_ok_signs(:(exp(atanh(x))), F, "x")
end

@testset "complex mode: exp(c acoth u) as σ ((u + 1)/(u - 1))^(c/2)" begin
    # (one radicand rational in x for real mode's radical steps; σ = ±1 locally constant multiplies the answer)
    for f in (:(exp(acoth(a * x)) / (c - a ^ 2 * c * x ^ 2) ^ 2), :(exp(3 * acoth(a * x)) * x ^ 2 * sqrt(c - a * c * x)),
              :(1 / (exp(3 * acoth(a * x)) * (c - a ^ 2 * c * x ^ 2))))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: real mode's acosh answers with √(u - 1) √(u + 1)" begin
    # (step AB inside real-first too: √(u² - 1) beside acosh(u) is the other branch for Re u < 0)
    for f in (:(x ^ 3 * acosh(a * x) ^ 3), :((d + e * x ^ 2) ^ 4 * (a + b * acosh(c * x))),
              :(((d - c ^ 2 * d * x ^ 2) * (a + b * acosh(c * x))) / x ^ 2))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: real mode's answers with Ei, Si, Ci, Shi, Chi, li2, polylog" begin
    # (after the complex routes refuse or prove the integral not elementary: real mode's answer, checked at every sign
    # pattern, as one ComplexSpecialTerm that evaluates those functions by their complex versions)
    for f in (:(x / (a + b * cos(x) ^ 2)), :((c + d * x) ^ 2 * sec(a + b * x) ^ 2), :((e + f * x) * (a + b * sin(c + d / x))),
              :(log(x) * sinh(a + b * x)), :(cosh(a + b / x ^ 2) / x), :((exp(x) * x ^ 2) / (1 - exp(2x))))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums
        @test any(rs -> rs isa Risch.ComplexSpecialTerm, F.rootsums)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
    F = Risch.risch_integrate(:((exp(x) * x ^ 2) / (1 - exp(2x))), :x; build = Risch.expr_build, lift = identity,
                              domain = :complex)
    z, h = 0.4 + 0.7im, 1e-6
    @test isapprox((F(z + h) - F(z - h)) / 2h, exp(z) * z ^ 2 / (1 - exp(2z)); rtol = 1e-6)
    @test occursin("polylog(3", string(F))
    # (Chi z = γ + log z + ∫₀ᶻ (cosh t - 1)/t dt off the real axis, the left half-plane too: it was 2πi off for
    # π/2 < arg z < π, and ∫ Chi(a + b x) sinh(a + b x) failed the scan's check)
    γ = Base.MathConstants.eulergamma
    for z in (0.7 + 0.5im, -1.0 + 0.5im, -1.0 - 0.5im, -0.4 + 2im, 2.0 - 1.3im)
        n = 2000
        quad = sum(t -> (cosh(t) - 1) / t, ((k - 1 / 2) / n * z for k in 1:n)) * z / n
        @test isapprox(Risch.complex_coshint(z), γ + log(z) + quad; atol = 1e-6)
    end
    F = Risch.risch_integrate(:(Chi(a + b * x) * sinh(a + b * x)), :x; build = Risch.expr_build, lift = identity,
                              domain = :complex)
    @test Risch.complex_answer_ok_signs(:(Chi(a + b * x) * sinh(a + b * x)), F, "x")
    # (real mode's real parts are not taken: x/(1 + x⁴)-like answers with repolylog stay refused, and a NotElementary
    # the fallback cannot answer is still thrown)
    @test_throws Risch.NotElementary Risch.risch_integrate(:(exp(x ^ 3)), :x; build = Risch.expr_build, lift = identity,
                                                           domain = :complex)
end

@testset "complex mode: Lambert W, Fresnel and Eₙ at complex points" begin
    # (principal W: w eʷ = z, |Im w| < π; W(-1) and W at the branch point)
    @test Risch.complex_lambertw(-1.0) ≈ -0.3181315052047642 + 1.3372357014306893im
    @test isapprox(Risch.complex_lambertw(-exp(-1)), -1; atol = 1e-7)
    for z in (0.4 + 0.3im, -0.8 - 0.03im, 12.0 - 40im, -3.0 + 0.0im)
        w = Risch.complex_lambertw(z)
        @test w * exp(w) ≈ z && abs(imag(w)) < π
    end
    # (FresnelS, FresnelC entire, S′(z) = sin(πz²/2); Eₙ(z) = ∫₁^∞ e^(-zt)/tⁿ dt)
    z, h = 0.7 - 1.2im, 1e-6
    @test (Risch.complex_fresnels(z + h) - Risch.complex_fresnels(z - h)) / 2h ≈ sin(π * z ^ 2 / 2)
    @test (Risch.complex_fresnelc(z + h) - Risch.complex_fresnelc(z - h)) / 2h ≈ cos(π * z ^ 2 / 2)
    @test Risch.complex_ei_n(2, z) ≈ -0.03545987717802057 + 0.18475352287441693im
    # (real mode's answers with them, after the complex routes refuse: 19 of the 2990 sample's 22)
    for f in (:(LambertW(a + b * x) ^ 4), :(x ^ 3 / LambertW(a * x)), :(1 / sqrt(c * LambertW(a + b * x))),
              :((c + d * x) ^ 2 * FresnelS(a + b * x)), :(Ei(-1, a + b * x)), :(x * Ei(-3, b * x)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: real mode's RootSums as ComplexRealRootSums" begin
    # (after the complex routes refuse: Σ α log W(α, x) with principal logarithms, checked at every sign pattern)
    for f in (:(1 / (x * (1 - x ^ 3) ^ (1 / 3) * (1 + x ^ 3))), :(atan(x * sqrt(1 - x ^ 2))),
              :(csc(c + d * x) / (a + b * sin(c + d * x) ^ 3)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test F isa Risch.ComplexIntegralWithRootSums && any(r -> r isa Risch.ComplexRealRootSum, F.rootsums)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: trigonometric functions as exponentials after the complex routes refuse" begin
    # (exact for every complex argument: (a + i a tan u)ⁿ cosᵐ u and the like become rational in exp(i u))
    for f in (:(cos(c + d * x) ^ 4 / (a + im * a * tan(c + d * x)) ^ 4), :(1 / (a + im * a * tan(c + d * x)) ^ 2),
              :((c + d * x) ^ 2 / (a + im * a * cot(e + f * x)) ^ 3))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test occursin("exp(", string(F)) && Risch.complex_answer_ok_signs(f, F, "x")
    end
    @test Risch.rewrite_trig_exp(:(x ^ 2 + 1), :x, Risch.expr_build, identity) === nothing
end

@testset "complex mode: step PB's and step CB's answers for every sign of the parameters" begin
    # (step PB: R(x/s)^e back as the integrand's (A + B xⁿ)^e/|K|^e, and asin v as atan(v/√(1 - v²)) in real-first;
    # step CB in real-first: the factor ∏ (c x)^r/(c^r x^r) · x^(m+1-n)/(xⁿ)^q, 1 for x, c > 0)
    for f in (:(x * sqrt(a + c * x ^ 4)), :(1 / (x * (a + b * x ^ 4) ^ (1 / 4))), :(x ^ 3 * (a + b * x ^ 3) ^ (2 / 3)),
              :(1 / sqrt((a - b * x ^ 4) / x ^ 2)), :(tan(x) / sqrt(a + b * cos(x) ^ 4)),
              :((c * x) ^ (1 / 2) / (a - b * x ^ 2) ^ (3 / 4)), :((a + b * x ^ 2) ^ (4 / 3) / (c * x) ^ (29 / 3)),
              :(x ^ (9 / 2) / (a * x ^ 2 + b * x ^ 5) ^ (1 / 2)),
              :(x ^ 8 / (a - b * x ^ 4) ^ (1 / 4)), :((a + b * x ^ 3) ^ (2 / 3) / (x ^ 3 * (a * d - b * d * x ^ 3))))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
    # (real mode's step PB answer itself, with the integrand's radical: for every sign)
    F = Risch.risch_integrate(:(x * sqrt(a + c * x ^ 4)), :x; build = Risch.expr_build, lift = identity)
    @test occursin("sqrt(a + c * x ^ 4)", string(F)) && Risch.complex_answer_ok_signs(:(x * sqrt(a + c * x ^ 4)), F, "x")
end

@testset "complex mode: step MR's radicals as the integrand's own" begin
    # (real-first: v^(1/q) of a radicand written with (sᵐ w)^e = s^(me) w^e, (N/D)^(p/q) = (N D^(q-1))^(p/q)/D^p, for
    # s, D > 0 only, as W^α v^β, W = t D^p/s^(me) with the integrand's radical t)
    for f in (:(exp(c * (a + b * x)) * sqrt(sech(a * c + b * c * x) ^ 2)), :(1 / (a - a * cosh(c + d * x)) ^ (1 / 2)),
              :((sec(e + f * x) * sqrt(c - c * sec(e + f * x))) / (a + a * sec(e + f * x)) ^ (3 / 2)),
              :((a * tanh(x) ^ 3) ^ (3 / 2)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: step XL's σ for every complex u in real-first" begin
    # (exp(atanh u) = (1 + u)^(1/2) (1 - u)^(-1/2) exactly: σ = √(1 + u) √(1 - u²)/(√(1 - u) (1 + u)), not √(w²)/w)
    f = :(sqrt(c - c / (a * x)) / (exp(acoth(a * x)) * x))
    F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test Risch.complex_answer_ok_signs(f, F, "x")
end

@testset "complex mode: the biquadratic step's √(-ab) written back as -i √a √b" begin
    # (step NP took √(ab), ab ≤ 0 on ℝ, as i √(-ab); the answer's √(-ab) and its sign √(-ab)/s held on ℝ only)
    for f in (:((1 + x) * sqrt(1 - x ^ 2) / (x ^ 2 * sqrt(1 - 1 / x ^ 2))),
              :((exp(3 * acoth(a * x)) * sqrt(c - a ^ 2 * c * x ^ 2)) / x ^ 3),
              :(exp(acoth(a * x)) / (c - a ^ 2 * c * x ^ 2) ^ (5 / 2)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
    # (real mode: √a √b in the answer, not the merged radical)
    F = Risch.risch_integrate(:((1 + x) * sqrt(1 - x ^ 2) / (x ^ 2 * sqrt(1 - 1 / x ^ 2))), :x;
                              build = Risch.expr_build, lift = identity)
    @test occursin("sqrt(1 - x ^ 2) * sqrt(1 - 1 / x ^ 2)", string(F))
end

@testset "complex mode: step NP's √(-u) written back as -i √u in real-first" begin
    # (u ≤ 0 on ℝ: i √(-u) = √u on ℝ only; F is algebraic in √(-u), so √(-u) ↦ -i √u holds for every complex x)
    for f in (:(sqrt(-1 - 4 * x ^ 2)), :(sqrt(-1 - coth(x) ^ 2)), :((-1 - cot(x) ^ 2) ^ (3 / 2)), :(sqrt(-1 - csc(x) ^ 2)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: the answer check retries a failing point in BigFloat" begin
    # (exact answers whose coefficients cancel: 1/(1 + a)³ at a = -1.07, and (c + d x)^(5/2)/(x⁴ (a + b x)^(5/2)),
    # which lost about 10⁻⁵ in Float64 at every step size)
    for f in (:(1 / (exp(3 * atanh(a + b * x)) * x ^ 3)), :((c + d * x) ^ (5 / 2) / (x ^ 4 * (a + b * x) ^ (5 / 2))))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
    # (a wrong answer is still refused: off by O(1) at any precision)
    @test !Risch.complex_answer_ok(:(sqrt(1 + x ^ 2)), :(x * sqrt(1 + x ^ 2) / 2), "x")
    @test !Risch.complex_answer_ok(:(1 / (a + x)), :(log(a + 2x)), "x")
end

@testset "complex mode: a Gaussian with a non-real linear or constant coefficient" begin
    # (e^(-x² + i x) = e^(-1/4) e^(-(x - i/2)²): NotElementary before, the erf term was admitted for real B, C₀ only)
    for f in (:(exp(-x ^ 2 + im * x)), :(x * exp(-x ^ 2 + im * x)), :(exp(-a * x ^ 2 + im * b * x)), :(exp(x ^ 2 + im * x)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: (c xⁿ)^(1/n) as κ x, κ constant off ℝ (steps XK, KP)" begin
    # ((c xⁿ)^(1/n)/x has a zero derivative for every complex x; (c xⁿ)^(1/n)/(xⁿ)^(1/n) only on x > 0)
    for f in (:(1 / (x * (a * x ^ n) ^ (1 / n))), :((c * x ^ n) ^ (1 / n) * (a + b * (c * x ^ n) ^ (1 / n))),
              :((c * x ^ 2) ^ (1 / n) / x))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
        @test !occursin("(x ^ n) ^ (1 / n)", string(F))
    end
end

@testset "complex mode: step MR with i as an opaque constant ((a + i a tan)^(3/2), real-first)" begin
    # (over ℚ(i) step MR refused the radicand a + i a s; real-first with im then ran step IP past its 30 s cap)
    f = :(cot(c + d * x) ^ 4 * (a + im * a * tan(c + d * x)) ^ (3 / 2) * (A + B * tan(c + d * x)))
    F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
    @test Risch.complex_answer_ok_signs(f, F, "x")
end

@testset "complex mode: real mode's real parts as holomorphic continuations (Cl₂, Re/Im Liₙ, Re/Im ₂F₁)" begin
    # (on the real line each continuation equals the real-part function it replaces)
    vals = Dict(:φ => 0.7, :ρ => 0.6, :σ => -1.3)
    ev(t) = t isa Symbol ? get(vals, t, t === :π ? π : t) : t isa Expr ?
        Risch.op_function(t)(map(ev, t.args[2:end])...) : t
    for t in (:(clausen2(φ)), :(clausen(2, φ)), :(clausen(3, φ)), :(repolylog(2, ρ, φ)), :(impolylog(3, ρ, φ)),
              :(repolylog(1, ρ, φ)), :(rehyp2f1(2, σ, ρ, φ)), :(imhyp2f1(1, σ, ρ, φ)))
        @test ev(Risch.holomorphic_real_parts(t)) ≈ ev(t) atol = 1e-12
    end
    # (asin, acos, acsc with Cl₂; atan(x) log(x)/x with Im Li₂ and Im Li₃; exp(-2 atan(a x)) with Re ₂F₁)
    for f in (:(asin(a * x) / x), :(acos(c * exp(a + b * x))), :(acsc(a * x ^ n) / x), :(atan(x) * log(x) / x),
              :(exp(-2 * atan(a * x))), :(exp(acsc(a * x)) / x),
              # (Im Li₂ with u/√(u²) sign factors, which pass at a < 0 < b with the complex zero only)
              :(x / (a + b / exp(x) + c * exp(x))))
        hyp = Risch.HYP_ANSWERS[]
        Risch.HYP_ANSWERS[] = true      # (the ₂F₁ answers; the suite turns HYP_ANSWERS off)
        F = try
            Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        finally
            Risch.HYP_ANSWERS[] = hyp
        end
        @test dok(F, f, :x)
        @test !any(n -> occursin(string(n), string(F)), Risch.REAL_PART_OPS)
    end
end

@testset "complex mode: real mode's √(A/B²) with the integrand's √A (asec, acsc)" begin
    # (√((x² - 1)/x²) is √(x² - 1)/|x| on ℝ: F′ = -f for Re x < 0 before; then F times the locally constant
    # √(x² - 1)/(x √((x² - 1)/x²)))
    for f in (:(((-1 + x ^ 2) ^ (5 / 2) * acsc(x)) / x ^ 3), :((x ^ 6 * asec(x)) / (-1 + x ^ 2) ^ (5 / 2)))
        F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
        @test Risch.complex_answer_ok_signs(f, F, "x")
    end
end

@testset "complex mode: real mode's answer with the integrand's own logarithms and radicals" begin
    # (real mode writes log(c xⁿ) as log c + n log x and (p B)ʳ as pʳ Bʳ, which hold for x > 0 and p > 0: the answer
    # with log x as (log(c xⁿ) - log c)/n, or times the locally constant (p B)ʳ/(pʳ (p B/p)ʳ); 2026-12-11)
    # (real-first's cap raised: these test the rewriting, not the time; 2305's real-mode answer takes ~8 s warm, past the
    # 30 s cap on a slow CI runner with compilation, macOS aarch64 on #255)
    hyp, cap = Risch.HYP_ANSWERS[], Risch.REAL_FIRST_TIME[]
    Risch.HYP_ANSWERS[] = false
    Risch.REAL_FIRST_TIME[] = 300.0
    try
        for f in (:((a + b * log(c * x ^ n)) / (x ^ 2 * sqrt(d - e * x) * sqrt(d + e * x))),
                  :((c - a ^ 2 * c * x ^ 2) ^ (3 / 2) / sqrt(asin(a * x))))
            F = Risch.risch_integrate(f, :x; build = Risch.expr_build, lift = identity, domain = :complex)
            @test Risch.complex_answer_ok_signs(f, F, "x")
        end
        # (real mode's NotElementary of an integrand without parameters, where the complex routes refuse; with a
        # parameter the refusal stands: real mode's decision can rest on the parameter's sign)
        @test_throws Risch.NotElementary Risch.risch_integrate(:(x / (sqrt(1 + x) * sqrt(1 - x + x ^ 2))), :x;
                                                               build = Risch.expr_build, lift = identity, domain = :complex)
    finally
        Risch.HYP_ANSWERS[] = hyp
        Risch.REAL_FIRST_TIME[] = cap
    end
end
