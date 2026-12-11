# Usage

```julia
integrate(ex, x)                 # indefinite integral
integrate(ex, x, y, …)           # iterated: ∫ … (∫ ex dx) dy …
integrate(ex, (x, a, b), …)      # definite: F(b) - F(a), possibly iterated
```

The answer is a term of the same package as `ex` (without a constant of integration), or an
[`IntegralWithRootSums`](@ref RischIntegrate.IntegralWithRootSums) when the logarithmic part of the Risch algorithm needs the roots of a polynomial of degree greater than 2.

The time to compute the first integral in a session can take a while. The package precompiles common routes on `Expr` terms; most of that compiled code is shared by every term type, but code specific to another term type is compiled when first needed.

```@setup latex
# show the answers of the examples as typeset math
# (SymJ shows its terms as typeset math itself, through its Latexify extension)
using Latexify, SymEngine, SymbolicUtils
for T in (SymEngine.Basic, SymbolicUtils.BasicSymbolic)
    @eval Base.show(io::IO, ::MIME"text/latex", ex::$T) =
        print(io, latexify(replace(string(ex), r"\b[A-Za-z]\w*\." => ""); cdot = false))   # SpecialFunctions.erf → erf
end
```

## Examples with different symbolic systems

### SymEngine.jl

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

### SymbolicUtils.jl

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

### Symbolics.jl

Symbolics wraps its SymbolicUtils terms in `Num`, which does not implement the TermInterface
methods: unwrap the integrand and the variable, and wrap the answer again.

```julia
using Symbolics
using RischIntegrate: integrate
@variables x

∫(f, x) = Num(integrate(Symbolics.unwrap(f), Symbolics.unwrap(x)))
∫(1 / (x^2 + 2), x)       # (1//2)*atan((1//2)*sqrt(2)*x)*sqrt(2)
```

### SymJ.jl

Integration with [SymJ.jl](https://github.com/jverzani/SymJ.jl) is provided by SymJIntegrate, which uses RischIntegrate and SymJOSR for performing integration. SymJIntegrate's
`integrate` method adds piecewise functions (`abs`, `sign`, `heaviside`), assumptions on the
parameters (`assume = …`), and definite integrals split at the integrand's singular points. That interface is recommended, but RischIntegrate's `integrate` also works on SymJ terms:

```@example symj
using SymJ: @syms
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

(The load order matters: load SymJ before RischIntegrate to avoid loss of precompiled code.)

### Giac.jl

Giac terms implement the TermInterface methods (through Giac's TermInterface extension) and are
integrated directly; Giac's `ln` is read as `log`:

```julia
using Giac
using RischIntegrate: integrate
@giac_var x

integrate(log(x)^2, x)      # 2*x-2*x*ln(x)+x*ln(x)^2
integrate(1 / (x^2 + 2), x) # 1/2*sqrt(2)*atan(sqrt(2)/2*x)
```

### Expr and other term types

The keywords `build` and `lift` say how the answer is built: `build(op, args...)` makes the term
for the function `op` (`+`, `*`, `sqrt`, `log`, …) applied to the terms `args` (similar to `TermInterface.maketerm`, but not the same), and `lift(n)`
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

## Assumptions

The package works with an integration variable and possibly symbolic parameters. The default assumptions on these are:

* the integration variable is assumed to be real *unless* the `domain` keyword argument is passed `:complex`---`:real` is the default.

* the symbolic parameters are assumed to be real and *generic* valued (expressions involving them are nonzero). A complex parameter is written with two real ones, e.g., `a + b*im`.

* Parameters can have sign assumptions specified through the `signs` or `sign` argument of `integrate` when the integration variable is real.

## What an answer means

By default, an answer `F` to `integrate(f, x)` satisfies `F′ = f` as functions of a real `x`, on each interval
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

### RootSums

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

### Answers with special functions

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

#### ₂F₁

For a radical of a binomial `α + βxⁿ` (`α > 0`), the part of a non-elementary integral (in the Risch sense) that is left after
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

### Non-elementary integrals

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

A [`RischNotImplemented`](@ref RischIntegrate.RischNotImplemented) error is thrown when the integrand lies outside the cases implemented. For
example a square root of a logarithm:

```@example symbolicutils
try
    integrate(sqrt(log(x)), x)
catch e
    sprint(showerror, e)
end
```

## A complex integration variable (experimental)

`integrate(f, x; domain = :complex)` (also `risch_integrate`, `@integrate`) asks for a local antiderivative in a
complex variable `x`: `F′ = f` holds as a holomorphic derivative wherever `F`, `f` and their branches are analytic.
Other symbols are parameters with generic real values. The default remains `domain = :real`.

Every answer is checked numerically before it is returned (with `verify = true`, the default): `F′ = f` at points off
the real axis, with the derivative taken in two directions, so that a point on a branch cut of `F` is not used.

For an integrand without `im`, real mode's answer is tried first. It is used when it is elementary (no RootSum,
exponential integral or dilogarithm) and passes that check at points near and far from the real axis, with the
parameters at every sign pattern (all positive, all negative, alternating). Branch-cut arguments with a parameter get
a complex zero, `sqrt(a + (0 + 0im))`, so the answer evaluates for negative `a` too. Otherwise, or after 30 seconds
of real mode, the complex routes below take over. They always answer integrands with `log(exp(u))`, and they go first
for integrands with `im` and for Gaussians, which they write with `erfi`. When they refuse, real mode's answer is
tried after all, checked the same way: for an integrand with `im`, and for an answer with `erf` or `erfi`.
Real mode's real parts of analytic functions (`clausen2`, `repolylog`, `impolylog`, `rehyp2f1`, `imhyp2f1`, as in
`∫ asin(a x)/x` or `∫ atan(x) log(x)/x`) are written as their holomorphic continuations, `Im Li₂(e^{iφ})` as
`(polylog(2, exp(im φ)) - polylog(2, exp(-im φ)))/(2im)`. Real mode's `√(A/B²)` (from `asec` and `acsc`), which is
`√A/|B|` on the real line, becomes `√A/B`, or the answer gets the factor `√A/(B √(A/B²)) = ±1`, constant where it is
smooth, as Rubi writes it.

| Integrand | Support | Answer |
|---|---|---|
| Rational functions, real parameters, with or without `im` (`1/(x - a*im)`) | yes | logarithms (and `atan` without `im`); a RootSum object for algebraic poles |
| `(a + b x)^p` times a polynomial; `u′ uᵖ`, `u′ exp(u)` (`cos(x) sqrt(2 + sin(x))`) | yes | the written power kept |
| `√q`, `1/√q` (`q` quadratic) times rational functions; rational functions of one `√q` | yes | logarithms, the written root kept |
| Functions of a principal root of an affine expression (`sin(√(1+x))/√(1+x)`, `exp(√x)`) | some | substitution in the root |
| Nested square roots matched by the chain rule | some | each written root kept |
| `exp`, trigonometric and hyperbolic functions of rational arguments; logarithms; mixed towers (`exp(x) log(x)`) | some | the Risch algorithm in the tower |
| Gaussians `exp(a x² + b x + c)`, `sin`, `cos` of quadratics | yes | `erfi(√a x + …)` with a complex `√a`, one form for either sign of `a` (`-i erf(i …)` for a term type without `erfi`, such as SymEngine) |
| Exponential, sine, cosine integrals and dilogarithms (`exp(x)/x`, `sin(x)/x`, `1/log(x)`, `log(x)/(x + 1)`) | some | a RootSum object holding the term |
| `atan`, `asin`, `acos` of rational arguments (powers up to three), by parts | some | the inverse function kept |
| Sums | term by term | every term must be supported |

The imaginary unit `im` may appear in the integrand: in rational functions, square roots of quadratics
(`1/sqrt(x^2 + im)`), Gaussians (`exp(im*x^2)`) and exp/trig towers (`exp(im*a*x)`). Parameters are real values; a
complex parameter is written with two real ones, `a + b*im`, as in `integrate(1/(x - (a + b*im)), x; domain =
:complex)`, which gives `log(x - a - b*im)`. A future release might allow parameters to be taken as generic complex
values instead. The `signs` and `sign` keywords are accepted and ignored: one answer holds for every real value of
the parameters, so there is no real form to choose (a front end such as SymJ passes its assumptions as `sign` on
every call). Not supported: definite and contour integrals, complex parameter values, and further integration of a
RootSum object. An unsupported input raises `RischNotImplemented`. Parameter values that make a
denominator, a slope, a leading coefficient or a discriminant vanish, or make poles coincide, are exceptional:
specialize the integrand and integrate again.

**Branches.** The complex routes keep written powers and logarithms as written (`log(exp(u))` keeps its locally
constant correction `x (log(exp(u)) - u)`), and identify logarithms only when their arguments are equal. An answer
from real mode may rewrite them (`exp(log(x))/x` gives `x`); it is used only when it passes the check above. Answers use principal
branches and may jump by constants across their cuts.

**The RootSum object.** When an answer needs a sum over the roots of a polynomial, or an exponential, sine or cosine
integral or a dilogarithm (Julia's `expinti`, `sinint`, `cosint` have no complex methods), the result is a
`RischIntegrate.ComplexIntegralWithRootSums`. Evaluate it as `F(z)` or `F(:x => z, :a => 2)` (real parameter values).
For expression input, `RischIntegrate.rename_parameters(F, :a => :u)` and `RischIntegrate.specialize_parameters(F,
:a => 2)` rename parameters or set exact rational values, and reject values that are exceptional. The object is not a
symbolic term: it cannot be differentiated or integrated further.

## Time limits

A time limit in seconds, `timeout`, ends a long call with [`TimedOut`](@ref RischIntegrate.TimedOut): no answer and
no decision, as for `RischNotImplemented`. It covers the whole call, the answer's check included, and may be passed
to `integrate` or `risch_integrate`. The call can overrun it by the length of one step that is not divided further
(rarely more than a few seconds), and the time includes compilation, so the first calls of a session are slow:

```julia
integrate(f, x; timeout = 10)       # an answer, NotElementary, RischNotImplemented, or TimedOut after about 10 s
```
