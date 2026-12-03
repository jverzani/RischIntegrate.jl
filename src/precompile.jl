# step PC: a precompile workload on Expr terms. The first integral of a session otherwise spends
# seconds compiling the algebra over ℚ, ℚ(i), quadratic extensions and parameter fields, which is
# shared by every term type. Runs only while the package is precompiled.
@setup_workload begin
    expr_build = (op, args...) -> Expr(:call, nameof(op), args...)
    workload = [:(x * exp(x)), :(1 / (x^3 + 1)), :(1 / (x^5 + x + 1)), :(log(x)^2), :(1 / (1 + cos(x)^2)),
                :(exp(x) * sin(x)), :(x^2 * cos(x)), :(tan(x)), :(1 / (a^2 * sin(x)^2 + b^2 * cos(x)^2)),
                :(x / (x^2 + a)), :(sqrt(1 + 2x)), :(1 / sqrt(1 - x^2)), :(atan(x)), :(exp(x) / (exp(x) + 1)),
                :(1 / (x * log(x))), :(exp(-x^2)), :(sin(x) / x), :(log(log(x))), :(exp(a * x) * cos(b * x)),
                :(x * asin(x)),
                # (radicals, trig rational functions over ℚ(i), hyperelliptic and Kummer routes: added after
                # a report of first-use times of 1–2 s for ∫ 1/(5 + 2 sin x - cos x), ∫ √(3 - x²))
                :(1 / (5 + 2 * sin(x) - cos(x))), :(sqrt(3 - x^2)), :(sqrt(x^2 + 1)), :(x / sqrt(1 - x^4)),
                :(1 / (x^4 + 1)), :(sqrt(7 - 2 * x^2)), :(x * (x^3 + 1)^(1 // 3)), :(1 / sqrt(x^3 + 1)),
                :(sqrt(x) / (x - 1)), :(1 / (sin(x) + cos(x))), :(sqrt(1 + sin(x))), :(exp(x) * sqrt(1 - exp(2x))),
                :(log(x) / (1 + x)), :(1 / (x^2 * sqrt(x^2 - 1))),
                # three and four parameters (each count, ℚ or ℚ(i), and tower level is a type of its own: a first call
                # with a, b, c, d otherwise compiled for 4–20 s)
                :((a + b * x)^2 / (c + x)), :(1 / ((a + x) * (b + c * x))), :((a + b * x + c * x^2) / (d + x^2)),
                :(x * log(a + b * x) * c), :(log(a + b * x) / (c + x)^2), :((a + b * log(x)) / (c * x)),
                :(exp(a * x) * (b + c * x)), :(exp(a * x) / (b + c * exp(a * x))),
                :(sin(a * x + b) * c), :(sin(a * x) * cos(b * x) * c), :(exp(a * x) * sin(b * x + c)),
                :(sqrt(a + b * x) * (c + x)), :(atan(a * x + b) * c), :(x / (a + b * x)^2 + c),
                :(log(a + b * x) / (c + d * x)), :(atan(a + b * x) / (c + d * x)), :(sin(a + b * x) * sin(c + d * x)),
                # (routes a first call still compiled after this workload, 0.2–10 s each, which made SymJIntegrate's
                # 0.5 s quick try of RischIntegrate fail in a fresh session; its bench/risch_precompile_gaps.jl. Each
                # runs in 0.25 s or less once compiled, 0.75 s together)
                :((a * csc(x))^m * (b * cot(x))^n), :(1 / (3 * cos(x) + 4 * sin(x) + 6)),
                :(cosh(x) * log(cosh(x)^2 + 1)^2), :(1 / (1 + 2 * cos(x))),
                :(((sqrt(3) - 3) * x^4 - 2 * sqrt(3) + 3) / (x^8 - x^4 + 1)), :(cos(x) * exp(2 * sin(x))),
                :(sqrt(x^4 + 1) / (1 - x^4)), :((5 - x) / ((2x + 3)^3 * sqrt(3 * x^2 + 2))),
                :(((2n * (p + 1) + 1) * c * x^(2n) + b * (n * p + n + 1) * x^n + a) * (b * x^n + c * x^(2n) + a)^p),
                :(1 / (coth(x)^3 + 1)), :(b^2 * sqrt(b * x) * (d * x + c)^n * (f * x + e) * x^2),
                :(tan(x) * sqrt(tan(x)^4 + 1)), :(asin(a * x)^3 / x^3), :(sqrt(a + a * cosh(x)) * x^3),
                :(x / (a + b * cos(x)^2)^2), :(1 / x + (1 / x + 1) / (x + log(x))^(3 // 2)),
                :(sqrt(3 - x^2) / x), :(1 / (1 + cos(x) / 2)), :(1 / log(x)^(1 + n)), :(exp(acsc(a * x)))]
    @compile_workload begin
        for f in workload
            try
                risch_integrate(f, :x; build = expr_build, lift = identity)
            catch
            end
        end
    end
end
