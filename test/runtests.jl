using RischIntegrate
using Test

# the decision tests expect NotElementary; ₂F₁ answers (phase 6) are switched on in their own testset
RischIntegrate.HYP_ANSWERS[] = false

include("test_integrate.jl")
include("test_trig.jl")
include("test_risch.jl")
include("test_tower.jl")
include("test_constants.jl")
include("test_flat_constants.jl")
include("test_apostol.jl")
include("test_macro.jl")
include("test_expr_tidy.jl")
include("test_hs_trig_lin.jl")
include("test_casbench_f.jl")
include("test_complex_variable.jl")
include("test_compile.jl")
