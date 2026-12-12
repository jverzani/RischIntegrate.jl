# RischIntegrate

[![Dev](https://img.shields.io/badge/docs-dev-blue.svg)](https://jverzani.github.io/RischIntegrate.jl/dev/)
[![Build Status](https://github.com/jverzani/RischIntegrate.jl/actions/workflows/CI.yml/badge.svg?branch=main)](https://github.com/jverzani/RischIntegrate.jl/actions/workflows/CI.yml?query=branch%3Amain)
[![Apostol, verified of 175: RischIntegrate 175, SymbolicIntegration Risch 97](https://img.shields.io/badge/apostol%2C%20verified%20of%20175-RischIntegrate%20175%20%C2%B7%20SymbolicIntegration%20Risch%2097-2f8a4c)](https://rawcdn.githack.com/jverzani/RischIntegrate.jl/02aa801380bcde9b050a389d8d28ec04c960dffb/benchmark/apostol/results/apostol_comparison.html)


A package for symbolic integration in Julia, for any symbolic term type that implements the `TermInterface.jl` methods `iscall`, `operation` and `arguments` (`SymbolicUtils.jl`, `SymEngine.jl`, `Expr`, ...). Only very light dependencies are required; all algebra is done by this module's own exact, dependency-free polynomial / rational-function types, and results are rebuilt by calling operations as functions.

This work follows Bronstein, [*Symbolic Integration I: Transcendental Functions*](https://books.google.com.sg/books?id=pwQyR3hayFMC&printsec=copyright#v=onepage&q&f=false). Bronstein's book covers the transcendental case, but this package also integrates many algebraic integrands (radicals of rational functions, including hyperelliptic and Kummer cases, nested radicals, radicals of exponential and trigonometric functions and radicands with symbolic parameters), along the lines Bronstein's unwritten *Symbolic Integration II* would have taken (see the [design notes](docs/src/design.md)). The package also gives non-elementary answers with special functions where they are standard (Ei, Si, Ci, Shi, Chi, erf, Li₂, Γ, ₁F₁, ₂F₁).

This was implemented by Claude Code, which presumably had "read" the book and then some.


## Example

The entry points are `integrate`, for the terms of a symbolic package, and the macro `@integrate`, for CAS-independent integration.


```{julia}
using RischIntegrate
using SymEngine: @vars
@vars x
integrate(exp(x) / (exp(x) + 1)^2, x) # indefinite, -1/(1 + exp(x))
integrate(sin(x), (x, 0, pi))         # definite, 2
```


Since `Expr` objects support `TermInterface.jl`, the package can be used without loading a symbolic package through the macro `@integrate`.

```{julia}
@integrate(x * exp(x), x)         # :((-1 + x) * exp(x))
@integrate(log(a + x)/x, x)       # :(log(a + x) * log(1 - (a + x) / a) + li2((a + x) / a))
@integrate(sin(x), (x, 0, pi))    # 2.0
```

There are some subtleties: other names are parameters, `$v` puts in the value of a variable `v`;
The bounds are evaluated as Julia values, so in an iterated integral over a region that is not a
rectangle, a bound in the variable of an outer integral must be quoted.
```{julia}
@integrate(x * y, (x, 0, :y), (y, 0, 1))              # 0.125, integrate over triangular region
```

## Comparisons

The Apostol badge links to a report comparing coverage and performance on 175 problems from Apostol's *Calculus* with this package with different symbolic systems in Julia, the `RischMethod` of `SymbolicIntegration.jl`, and Giac's own implementation of integration. Giac is an order of magnitude faster; `RischIntegrate.jl` has slightly better coverage.

Development was greatly aided by a wider set of 1680 sample problems collected by [`SymbolicIntegration.jl`](https://github.com/JuliaSymbolics/SymbolicIntegration.jl), the results are:

| System | Verified¹ (of 1680) | Unevaluated | Timed out | Total time³ | Median time (verified) |
|:---|---:|---:|---:|---:|---:|
| `RischIntegrate.jl` (`Expr` terms) | 1673 (99.6%)² | 7 | 0 | 0.9 min | < 0.005 s |
| Giac 2.0.0 (`Giac.jl` 0.14.3) | 1534 (91.3%) | 127 | 0 | 0.3 min | < 0.005 s |
| SymPy 1.14.0 (`SymPyPythonCall.jl` 0.5.1) | 1333 (79.3%) | 251 | 63 | 84 min | 0.03 s |


¹ Answers may contain special functions, as Rubi's do. An answer counts as verified when its derivative matches the integrand numerically at two points (parameters set to fixed positive values). An answer that only fails there because it is written for the real line (`ln|u|`, `sign(u)`) and the points are outside its domain was checked again at two real points of the domain. For SymPy, parameters were declared positive, to match the assumptions of this package.

² Two answers, 423 (∫ x²⁰ eˣ dx) and 541 (a rational function times 1/√(x⁴ + 4x³ + 2x² + 1)), pass the check only in 256-bit arithmetic, which is used when the double-precision check fails. Their answers involve heavy cancellation: coefficients up to 20! ≈ 2.4·10¹⁸ for 423, and the log of a ratio of nearly cancelling degree-10 polynomials for 541; in 512-bit arithmetic their derivatives match the integrands to a relative error of about 10⁻⁸⁰. The 7 unevaluated problems are 6 decided not elementary and 1 not implemented. The Giac and SymPy rows, and the timings in ³, were measured with v1.2.0.

³ On the 1306 problems all three verify, the totals are 61 s (RischIntegrate), 3.3 s (Giac) and 10.1 min (SymPy). Most of RischIntegrate's time is Julia compiling code the first time a problem reaches it: run again in the same session, the same problems take about 7 s. The total for v1.4.0 is scaled from runs of v1.3.0 and v1.4.0 under the same machine load (6.1 and 3.4 min); v1.3.0 took 2.1 min on an idle machine. v1.5.0 takes the same time as v1.4.0, run alternately under the same load (85–95 s and 91–92 s). v1.5.1 takes the same time as v1.5.0, measured the same way (99–103 s and 103–104 s). v1.6.0 is faster than v1.5.1, measured the same way (61–70 s against 85–87 s), so the table's total is scaled from 1.2 to 0.9 min. v1.7.0 takes the same time as v1.6.0, measured the same way under heavier load (80–113 s and 81–122 s). v1.8.0 takes the same time as v1.7.0, measured the same way (53 s for both).
