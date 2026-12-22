import Critical.SpatialRestartFourthTaylor

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

variable (μ ρ f g)
def translate (z : UnitTorus) (f : Field) : Field := ⟨fun x => f (x-z),by fun_prop⟩

def average (μ : Law) (f : Field) : Field := ⟨fun x => ∫ z, f (x-z) ∂(μ : Measure UnitTorus),by
  have hc : Continuous (fun p : UnitTorus × UnitTorus => f (p.1-p.2)) := by fun_prop
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ:=(μ : Measure UnitTorus)) hc isCompact_univ⟩

theorem avg (x : UnitTorus) :
    average μ f x = ∫ z, f (x-z) ∂(μ : Measure UnitTorus) := rfl

theorem avg_translate (z : UnitTorus) :
    average μ (translate z f) = translate z (average μ f) := by
  ext x
  exact integral_congr_ae (Eventually.of_forall fun y => congrArg f (sub_right_comm x y z))

theorem avg_add : average μ (f+g) = average μ f + average μ g := by
  ext x
  simp only [avg,ContinuousMap.add_apply]
  exact integral_add ((show Continuous (fun z => f (x-z)) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((show Continuous (fun z => g (x-z)) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem avg_sub : average μ (f-g) = average μ f - average μ g := by
  have h := avg_add μ (f-g) g
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem avg_scale (c : ℝ) : average μ (c • f) = c • average μ f := by
  ext x
  simp only [avg,ContinuousMap.smul_apply,integral_smul]

theorem avg_comm : average μ (average ρ f) = average ρ (average μ f) := by
  ext x
  simp only [avg]
  let F (z w : UnitTorus) := f (x-z-w)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry;fun_prop
  have hi := hc.integrable_of_hasCompactSupport
    (μ:= (μ : Measure UnitTorus).prod ρ) (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hi]
  exact integral_congr_ae (.of_forall fun y => integral_congr_ae
    (.of_forall fun z => congrArg f (sub_right_comm x z y)))

end Critical.Shield.Spatial.Quartic
