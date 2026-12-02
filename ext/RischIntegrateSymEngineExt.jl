module RischIntegrateSymEngineExt

using RischIntegrate
import SymEngine

Base.diff(F::ComplexIntegralWithRootSums, x::Union{SymEngine.Basic,SymEngine.BasicType}) =
    RischIntegrate.complex_integral_derivative(F, x)

exact_rational(v::Union{Integer,Rational}) = true
exact_rational(v::Union{SymEngine.Basic,SymEngine.BasicType}) =
    SymEngine.BasicType(v) isa Union{SymEngine.BasicType{Val{:Integer}},SymEngine.BasicType{Val{:Rational}}}
exact_rational(v) = false

function SymEngine.subs(F::ComplexIntegralWithRootSums, ps::Pair...)
    F.integrand isa Union{SymEngine.Basic,SymEngine.BasicType} || throw(ArgumentError(
        "SymEngine.subs requires a SymEngine-based complex RootSum answer"))
    all(p -> p.first isa Union{SymEngine.Basic,SymEngine.BasicType} &&
             SymEngine.is_symbol(p.first), ps) ||
        throw(ArgumentError("substitution keys must be SymEngine parameter symbols"))
    names = String[string(p.first) for p in ps]
    if all(p -> exact_rational(p.second), ps)
        values = Dict{String,Any}(string(p.first) => RischIntegrate.leaf_rational(p.second) for p in ps)
        replacements = Dict(p.first => SymEngine.Basic(values[string(p.first)]) for p in ps)
        replace(t) = t isa Union{SymEngine.Basic,SymEngine.BasicType} ? SymEngine.subs(t, replacements) : t
        return RischIntegrate.specialize_complex_parameters(F, names, values, replace)
    end
    all(p -> p.second isa Union{SymEngine.Basic,SymEngine.BasicType} &&
             SymEngine.is_symbol(p.second), ps) ||
        throw(ArgumentError("use only symbolic parameter renames or exact rational specializations"))
    targets = String[string(p.second) for p in ps]
    replacements = Dict(p.first => p.second for p in ps)
    rename(t) = t isa Union{SymEngine.Basic,SymEngine.BasicType} ? SymEngine.subs(t, replacements) : t
    RischIntegrate.rename_complex_parameters(F, names, targets, rename)
end

SymEngine.subs(F::ComplexIntegralWithRootSums, ps::AbstractDict) = SymEngine.subs(F, collect(pairs(ps))...)
SymEngine.subs(F::ComplexIntegralWithRootSums, from::Union{SymEngine.Basic,SymEngine.BasicType}, to) =
    SymEngine.subs(F, from => to)

end
