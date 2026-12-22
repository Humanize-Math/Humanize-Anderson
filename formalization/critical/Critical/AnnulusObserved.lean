import Critical.AnnulusOuter

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularObservedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}

variable {β Z σ : ℝ} (y : Contact Ω β) (ha : Screen.Near y.a β) (hb : β ≤ 1) (hs : 0 < σ)
    {f : Fourier → ℝ} (hf : RealAxis.Controlled Z f)

def price (t σ : ℝ) := ‖image‖ * ((σ⁻¹)^2*(4/t)^2)

include ha hb hs hf

theorem probe_smooth (z : Ω) : ContDiffAt ℝ 1 (probe y.s σ f) (y.fixedG z) := by
  have hh : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have he : ContDiff ℝ 1 image := image.contDiff
  exact hh.contDiffAt.comp _ (he.contDiffAt.comp _ (outer_smooth y ha hb hs z))

theorem probe_cost (z : Ω) :
    ‖fderiv ℝ (probe y.s σ f) (y.fixedG z)‖ ≤ price y.S σ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold price;positivity) ?_
  intro T
  have hh : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have hc := (outer_smooth y ha hb hs z).differentiableAt le_rfl
  have ht := ((hh.differentiable le_rfl _).hasFDerivAt.comp (y.fixedG z)
    (image.hasFDerivAt.comp (y.fixedG z) hc.hasFDerivAt)).fderiv
  unfold probe
  change ‖fderiv ℝ (f ∘ image ∘ out y.s σ) _ _‖ ≤ _
  rw [ht,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Real.norm_eq_abs,
    price,mul_assoc]
  exact (scalar_cost hf _ _).trans (mul_le_mul_of_nonneg_left
    (outer_deriv y ha hb hs z T) (norm_nonneg image))

theorem probe_gap (z z' : Ω) :
    dist (probe y.s σ f (y.fixedG z)) (probe y.s σ f (y.fixedG z')) ≤
      price y.S σ * dist (y.fixedG z) (y.fixedG z') := by
  rw [Real.dist_eq]
  refine (hf.lip _ _).trans ?_
  rw [dist_eq_norm,dist_eq_norm,← map_sub,price,mul_assoc]
  exact (image.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (outer_gap y ha hb hs z z') (norm_nonneg image))

def compressedSensor {B : Ω → ℝ} (hb₀ : ∀ z, B z = pinnedTest y.s σ f (triple y z)) :
    Tangent.Sensor y.fixedG B (fun z => fderiv ℝ (probe y.s σ f) (y.fixedG z)) where
  read := probe y.s σ f
  actual z := by rw [(terminal_spec y z ha hb).2,probe_eq,hb₀]
  smooth := probe_smooth y ha hb hs hf
  derivative z := ((probe_smooth y ha hb hs hf z).differentiableAt le_rfl).hasFDerivAt
  bound := by
    refine ⟨1,fun z => ?_⟩
    rw [hb₀,Real.norm_eq_abs]
    exact hf.bound _
  lip := by
    refine ⟨⟨price y.S σ, by unfold price;positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨z,rfl⟩ _ ⟨u,rfl⟩
    exact probe_gap y ha hb hs hf z u

end Critical.Shield.Method.Vary.Lens.Annular
