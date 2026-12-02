# Usage

```julia
integrate(ex, x)                 # indefinite integral
integrate(ex, x, y, …)           # iterated: ∫ … (∫ ex dx) dy …
integrate(ex, (x, a, b), …)      # definite: F(b) - F(a)
```

The answer is a term of the same package as `ex` (without a constant of integration), or an
[`IntegralWithRootSums`](@ref RischIntegrate.IntegralWithRootSums) when the logarithmic part needs the roots of a polynomial of degree
greater than 2.

```@setup latex
# show the answers of the examples as typeset math
# (SymJ shows its terms as typeset math itself, through its Latexify extension)
using Latexify, SymEngine, SymbolicUtils
for T in (SymEngine.Basic, SymbolicUtils.BasicSymbolic)
    @eval Base.show(io::IO, ::MIME"text/latex", ex::$T) =
        print(io, latexify(replace(string(ex), r"\b[A-Za-z]\w*\." => ""); cdot = false))   # SpecialFunctions.erf → erf
end
```

## SymEngine.jl

```@example symengine
using SymEngine: @vars
using RischIntegrate: integrate
@vars x y

integrate(x * exp(x), x)
```

```@example symengine
integrate(1 / (1 + cos(x)^2), x)          # continuous on the whole real line
```

```@example symengine
integrate(sqrt(x) / (x - 1), x)           # radicals by substitution
```

```@example symengine
integrate(x * y, x, y)                     # iterated
```

## SymJ.jl

[SymJ.jl](https://github.com/jverzani/SymJ.jl) loads an extension with RischIntegrate. Its
`integrate` method adds piecewise functions (`abs`, `sign`, `heaviside`), assumptions on the
parameters (`assume = …`), and definite integrals split at the integrand's singular points:

```@example symj
using SymJ
using RischIntegrate: integrate
@syms x

integrate(log(x)^2, x)
```

```@example symj
integrate(1 / (x * sqrt(x^2 + 1)), x)
```

```@example symj
integrate((5 - sin(x)) * sqrt(sin(x)^2 + cos(x)^2), (x, 0, π))   # mass of a half circle
```

## SymbolicUtils.jl

SymbolicUtils terms implement the TermInterface methods and are integrated directly. Constants
such as `sqrt(2)` are kept exact (they are built with `TermInterface.maketerm`; SymbolicUtils
would otherwise evaluate `sqrt(2)` to a floating point number):

```@example symbolicutils
using SymbolicUtils: @syms
using RischIntegrate: RischIntegrate, integrate
@syms x::Real a::Real

integrate(1 / (x^2 + 2), x)
```

```@example symbolicutils
integrate(exp(a * x) * sin(x), x)
```

## Symbolics.jl

Symbolics wraps its SymbolicUtils terms in `Num`, which does not implement the TermInterface
methods: unwrap the integrand and the variable, and wrap the answer again.

```julia
using Symbolics
using RischIntegrate: integrate
@variables x

∫(f, x) = Num(integrate(Symbolics.unwrap(f), Symbolics.unwrap(x)))
∫(1 / (x^2 + 2), x)       # (1//2)*atan((1//2)*sqrt(2)*x)*sqrt(2)
```

## Giac.jl

Giac terms implement the TermInterface methods (through Giac's TermInterface extension) and are
integrated directly; Giac's `ln` is read as `log`:

```julia
using Giac
using RischIntegrate: integrate
@giac_var x

integrate(log(x)^2, x)      # 2*x-2*x*ln(x)+x*ln(x)^2
integrate(1 / (x^2 + 2), x) # 1/2*sqrt(2)*atan(sqrt(2)/2*x)
```

## Expr and other term types

The keywords `build` and `lift` say how the answer is built: `build(op, args...)` makes the term
for the function `op` (`+`, `*`, `sqrt`, `log`, …) applied to the terms `args`, and `lift(n)`
turns a Julia number into a term. By default operations are called as functions. For `Expr`:

```@example expr
using RischIntegrate: integrate
build(op, args...) = Expr(:call, nameof(op), args...)

integrate(:(x * exp(x)), :x; build = build, lift = identity)
```

The macro [`@integrate`](@ref) does this without quoting, so no symbolic package is needed
(`$v` puts in the value of a variable `v`):

```@example expr
using RischIntegrate
@integrate(x * exp(x), x)
```

```@example expr
@integrate(sin(x), (x, 0, π))
```

The bounds of a definite integral are evaluated, so a bound in the variable of a later integral is
quoted. Over the region between y = x² and y = x for 0 ≤ x ≤ 1:

```@example expr
@integrate(x + y, (y, :(x^2), :x), (x, 0, 1))
```

## What an answer means

An experimental `domain = :complex` option is available for indefinite integration. It currently
supports rational functions with generic real parameters, including parameter-dependent residues.
It also supports a single rational power of an affine function, such as `sqrt(a + b*x)` or
`1 / sqrt(a + b*x)`, multiplied by a polynomial in `x` over the real parameter field.
The original
power is retained to preserve its branch; Julia's real-only `cbrt` is not supported in this mode.
It also recognizes some derivative-matched substitutions involving a written rational power
or exponential, such as `cos(x)*sqrt(2 + sin(x))` and `cos(x)*exp(2*sin(x))`.
The multiplier may include a polynomial of degree up to eight in the substitution argument,
as in `log(x)/(x*sqrt(1 + log(x)))`. The written power is retained; general radical
substitutions are not supported. Some additional rational-power multipliers are handled by
solving an exactly checked differential equation while retaining the written power, for example
`sin(x)/sqrt(cos(x)^3)` and `(1-2*x+x^2)^(1//5)/(1-x)`.
Some functions of a principal root of an affine expression are supported using the root itself
as a substitution variable, including `sin(sqrt(1+x))/sqrt(1+x)`, `exp(sqrt(x))`, and
`2^sqrt(x)/sqrt(x)`. This route supports roots of orders two through eight and selected
meromorphic functions; it does not generally support unrelated or nested radicals. Some direct
chain-rule matches for nested square roots are supported separately, preserving each written
root, such as `x/(sqrt(1+x^2)*sqrt(1+sqrt(1+x^2)))` and
`x/sqrt(1+x^2+(1+x^2)^(3//2))`. For a
parameter-dependent affine radicand, a zero slope requires reintegration.
It also supports square roots and reciprocal square roots of quadratic polynomials with generic real
parameter coefficients, including identically repeated roots, multiplied by rational functions in
`x` over the rational parameter field. It also supports rational expressions in `x` and a single
square root of a squarefree quadratic with rational coefficients, including square roots in
denominators; it retains the written square root rather than choosing a real branch.
Explicit sums and differences of supported integrands are
integrated term by term; every term must be supported. Elementary tower integrals can also use
arithmetic combinations and integer powers of `exp` and trigonometric or hyperbolic functions with
rational arguments, such as `x^2 * exp(x^3)`, `sin(1/x)/x^2`, and `exp(x)/(1 + exp(x))`.
Not every such integral has a supported answer. The logarithmic
route also accepts some arithmetic combinations of independent and nested logarithms, such as
`log(x + 1)/x + log(x)/(x + 1)` and `log(log(x))/(x*log(x))`. Repeated logarithms with
exactly equal arguments can share a tower generator, but distinct arguments with dependent
logarithmic derivatives are refused when their branch-dependent difference cannot be preserved.
Some mixed towers are also supported, for example `exp(x)*log(x)`, `sin(x)*log(x)`,
and `x*exp(x^2)*log(x)`. Logarithms can also contain rational combinations of exponentials
or trigonometric and hyperbolic functions with rational arguments, as in
`exp(x)*log(1+exp(x))/(1+exp(x))`. Direct tower parsing of nested combinations such as
`log(exp(x))` and `exp(log(x))` remains gated, as do dependent logarithms whose written branches
cannot be preserved. A derivative-matched substitution can handle some such integrands without
rewriting the nested expression. Not every mixed tower has a supported answer. Outputs may include
rational tower terms, logarithms, arctangents, and implicit residue RootSums. Gaussian exponentials
with a quadratic polynomial argument and one exponential tower generator can also produce `erf`,
for example `exp(a*x^2 + b*x + c)` or `x^2*exp(-x^2)`. The complex renderer uses `erf`
with a complex square root for either sign of the generic real quadratic coefficient; its
vanishing requires reintegration. Some exponential, sine, and cosine integrals and dilogarithms
are also supported, for example `exp(x)/x`, `x*exp(x^2)/(1+x^2)`, `sin(x)/x`,
`cos(x)/x`, `1/log(x)`, and `log(x)/(x + 1)`.
An isolated `log(exp(u))` can be integrated when `u` can: the answer retains the locally
constant correction `x*(log(exp(u))-u)` rather than identifying the two expressions.
Quadratic trigonometric integrands such as `sin(x^2)` and `cos(a*x^2+b*x+c)` can also
produce callable complex answers using `erf`; parameter values where the quadratic coefficient
vanishes require reintegration.
Some products of `atan`, `asin`, or `acos` of rational arguments, including powers up to three,
are integrated by parts. The original inverse function is retained, and the remaining integrals
must themselves be supported by the complex route. Selected `acot`, `asec`, and `acsc` integrals,
inverse functions of affine principal radicals or affine exponentials, and
`exp(atan(u))` times a rational function of `x` and `sqrt(1+u^2)` are also supported when the
corresponding substitution or differential equation can be solved. The last route currently
requires rational coefficients in `u` and the algebraic multiplier.
Answers are local to analytic branches;
specializations that make generic parameter denominators vanish require reintegration.
The shared tower reduction converts audited pairs of exponential integrals to the entire `sinint`
function, avoiding artificial branch cuts, including at the removable singularity of `sin(x)/x`.
Audited cosine pairs render as `cosint` with its principal logarithmic branch and singularity at zero.
Other pairs remain as exponential integrals.
The dilogarithm route currently accepts
a single affine written logarithm and individual simple poles; factored logarithms and real-form
dilogarithm groups remain gated. Some quadratic algebraic residues in towers are rendered as
complex logarithms or arctangents, with locally valid branches. Algebraic residues over parameter
fields and other special-function or algebraic real-form outputs remain unsupported. In particular, real-form Euler
substitutions and special-function fallbacks are not generally valid complex-domain routes:
their branch choices and numerical representations require individual auditing. For example,
the real dilogarithm route can split `log(x^2 - 1)` into separate logarithms, which need not
equal the written principal logarithm. The real special-function fallback also uses real-line
evaluation, and the available `expinti`, `sinint`, and `cosint` methods do not evaluate complex
arguments; callable complex answers display `expinti` but evaluate it using complex `expint`
with principal-branch correction. They evaluate `sinint` using an entire complex continuation
rather than the real-only Julia method, and `cosint` using its principal complex continuation.
On the negative real branch cut, signed imaginary zero selects the upper or lower boundary value
for `expinti` and `cosint`.
A frontend must
represent `erf`; SymEngine can represent and differentiate it, but
its numeric evaluation of complex `erf` is not implemented. Complex RootSum answers evaluate
their error-function terms through SpecialFunctions.jl. The logarithmic answer can introduce additional
branch cuts; its derivative is valid where the answer
and integrand are both analytic.
Unsupported inputs raise `RischNotImplemented`.
The result differentiates to the integrand locally wherever both expressions and their selected
branches are analytic. Definite and contour integration, complex parameters, and the `signs` and
`sign` keywords are not supported in this mode. The default remains `domain = :real`.
Nested integrations inherit the active domain; explicitly changing it within an integration is
rejected. The complex route shares rational reduction and explicit-sum dispatch with the real
route, but retains separate branch-sensitive output and RootSum evaluation.
Parameter values that make an output denominator, an affine slope, a quadratic leading coefficient,
an exponential or trigonometric frequency used in a denominator, or a generically nonzero quadratic
or residue discriminant vanish are exceptional, as are parameter
values that make an input logarithm's argument identically zero, and parameter
values where poles of a rational multiplier coincide with each other or with a branch point;
they require a separate integration after specialization.

When poles or tower residues cannot be expressed by the elementary route, or for audited
exponential-integral, sine-integral, cosine-integral, and dilogarithm terms, the result is a
`ComplexIntegralWithRootSums`. Its RootSum terms represent
a finite sum over the roots of a polynomial without
requiring explicit roots. Call it as `F(z)` or `F(:x => z, :a => 2, ...)` for real parameter
values. Numerical evaluation uses floating-point roots and principal logarithms; nearby or repeated
poles may be numerically indistinguishable and cause an error. `diff(F, :x)` returns the original
integrand for an expression result; with SymEngine input, `SymEngine.diff(F, x)` returns the
original SymEngine expression. The derivative is valid under the same generic-parameter and local
branch conditions as the result. Parameters can be renamed simultaneously with
`rename_parameters(F, :a => :u, :b => :v)` for expression input, or
`SymEngine.subs(F, a => u, b => v)` for SymEngine input. Renames must be one-to-one and cannot
merge parameters or rename them to the integration variable. Exact rational parameter values can
be substituted using `specialize_parameters(F, :a => 2)` for expression input or
`SymEngine.subs(F, a => 2)` for SymEngine input. The operation checks denominator, pole, and
branch-point degeneracies exactly and rejects exceptional or unverifiable cases; specialize the
integrand and reintegrate for those cases. Partial specialization remains generic in the remaining
parameters. Floating-point and general symbolic replacements are not supported. Differentiation
with respect to parameters and further symbolic integration are also unsupported; this object is
not itself a symbolic frontend term.

An answer `F` to `integrate(f, x)` satisfies `F′ = f` as functions of a real `x`, on each interval
where the integrand's radicals are real (their radicands positive) and that contains no pole of
`f` or `F`. Other symbols are parameters, and the answer holds **for every generic real value of
them**, not only for positive ones: ``∫ 1/(x^2 + a)`` is ``\operatorname{atan}(x/\sqrt a)/\sqrt a``,
correct for ``a < 0`` too, where ``\sqrt a`` is imaginary.

- A logarithm ``\log w`` of a negative ``w`` differs from ``\log|w|`` by the constant ``iπ``. Where
  a radical of a parameter is taken out, as in ``(c\,V)^e = c^e V^e``, the answer carries the factor
  ``(c\,V)^e/(c^e V^e)``, which is ``1`` for ``c > 0`` and constant on each interval for any sign of ``c``.
- A sign is used only when it is known: a rational number, a constant such as ``π``, or the
  caller's sign oracle (the `sign` keyword, step SO), which can give simpler real forms.
- Special functions follow the same rule where a single form exists for every sign. ``Li_2`` answers
  hold on the interval next to the zero of the logarithm's argument, and ``{}_2F_1`` answers hold where
  the hypergeometric argument is below 1.

## Non-elementary integrals

Integrals that can be written with the special functions of
[SpecialFunctions.jl](https://github.com/JuliaMath/SpecialFunctions.jl) (`expinti`, `sinint`,
`cosint`, `erf`, `erfi`) and [PolyLog.jl](https://github.com/Expander/PolyLog.jl) (`li2`) are
returned that way, when the term type has methods for them (SymbolicUtils does):

```@example symbolicutils
integrate(exp(-x^2), x)
```

```@example symbolicutils
integrate(sin(x) / x, x)
```

```@example symbolicutils
integrate(log(x) / (1 + x), x)
```

If the term type has no method for the special function (e.g. `sinint(x)` for a symbolic `x`),
the call raises its `MethodError`. [`NotElementary`](@ref RischIntegrate.NotElementary) is thrown
when the integral is proved to be non-elementary and has no such form:

```@example symbolicutils
try
    integrate(exp(x) / log(x)^2, x)
catch e
    sprint(showerror, e)
end
```

and [`RischNotImplemented`](@ref RischIntegrate.RischNotImplemented) when the integrand lies outside the cases implemented, for
example a square root of a logarithm:

```@example symbolicutils
try
    integrate(sqrt(log(x)), x)
catch e
    sprint(showerror, e)
end
```

A time limit in seconds, `timeout`, ends a long call with [`TimedOut`](@ref RischIntegrate.TimedOut): no answer and
no decision, as for `RischNotImplemented`. It covers the whole call, the answer's check included, and may be passed
to `integrate` or `risch_integrate`. The call can overrun it by the length of one step that is not divided further
(rarely more than a few seconds), and the time includes compilation, so the first calls of a session are slow:

```julia
integrate(f, x; timeout = 10)       # an answer, NotElementary, RischNotImplemented, or TimedOut after about 10 s
```

## Non-elementary algebraic integrals: ₂F₁

For a radical of a binomial `α + βxⁿ` (`α > 0`), the part of a non-elementary integral that is left after
the algebraic and logarithmic parts is written with Gauss's hypergeometric function
(`HypergeometricFunctions._₂F₁`), as Rubi does:
`∫ xᵐ(α + βxⁿ)^q dx = α^q x^(m+1)/(m+1) ₂F₁(-q, (m+1)/n; (m+1)/n + 1; -βxⁿ/α)`. The answer is an
`IntegralWithRootSums` (the ₂F₁ terms are evaluated numerically):

```@example symengine
F = integrate(sqrt(x^3 + 1), x)
```

```@example symengine
F(2.0) - F(1.0)
```

Set `RischIntegrate.HYP_ANSWERS[] = false` to get [`NotElementary`](@ref RischIntegrate.NotElementary) instead.

## RootSums

When the residues of the logarithmic part are algebraic of degree greater than 2, the answer is
an [`IntegralWithRootSums`](@ref RischIntegrate.IntegralWithRootSums): an elementary term plus sums over the roots of a polynomial.
It can be evaluated numerically; the logarithms are continued along the real line, so
`F(b) - F(a)` is a definite integral:

```@example symengine
F = integrate(1 / (x^5 + x + 1), x)
```

```@example symengine
F(2.0) - F(1.0)
```

An answer with parameters is evaluated with values for them, as pairs after the variable's (real values):

```@example symengine
@vars a b
G = integrate(1 / (x^4 + a * x + b), x)
G(x => 2.0, a => 1.0, b => 3.0) - G(x => 1.0, a => 1.0, b => 3.0)
```
