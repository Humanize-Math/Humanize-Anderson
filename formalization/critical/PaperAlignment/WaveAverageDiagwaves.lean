import PaperAlignment.WaveAverageDiameter

/-! The diagonal variance at any fixed frequency is O(R⁴) times
the weighted covariance mass. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)

open Seed

namespace Width
variable {y} (w : Width y) {B : ℝ}

theorem diagwaves (hs : Covariant Q y.unsmoothed) (hr : ∀ ω, PreservesReal (y.field ω))
    (p : Grid 4) (hw : w.t*(3/2*frequency p) ≤ 1/2)
    (hB : Weighted Q (w.centered Q) (Real.sqrt y.S) B) :
    ProbabilityTheory.variance (fun ω => U y 0 ω - U y p ω) μ₀ ≤
      price p ^2 * y.S^2 * B := by
  let X (ω : Ω) := U y 0 ω - U y p ω
  let m := ∫ ω, X ω ∂μ₀
  let a := difference p (w.undo p)
  let d := 1+(w.undo p)^2
  have ha : Continuous a := difference_cont _ _
  have hx : Represents νₑ (w.centered Q) (fun ω => X ω - m) a :=
    w.recenter Q (w.difference_raw hr p) ha.measurable (difference_bound _ _)
  have hc : MemLp (fun ω => X ω - m) 4 μ₀ :=
    (w.field hs).four hx ha.measurable (difference_bound _ _) (by positivity)
  have hm : AEMeasurable X μ₀ := by
    simpa only [sub_add_cancel] using hc.aestronglyMeasurable.aemeasurable.add_const m
  have hu (z : Two) : ‖Stay.Source.EndpointKernel.two a a z‖ ≤ d*d := by
    rw [Stay.Source.EndpointKernel.two,norm_mul,Complex.norm_conj]
    exact mul_le_mul (difference_bound _ _ _) (difference_bound _ _ _) (norm_nonneg _)
      (by unfold d; positivity)
  have hb (z : Two) : ‖Stay.Source.EndpointKernel.two a a z‖ ≤
      price p ^2 * y.S^2 * (1+diameter z/Real.sqrt y.S)^4 := by
    rw [Stay.Source.EndpointKernel.two,norm_mul,Complex.norm_conj]
    have h₁ := w.difference_price p hw z.1 (diameter_left z)
    refine (mul_le_mul h₁ (w.difference_price p hw z.2 (diameter_right z)) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_
    ring
  have hj : Integrable (fun z => Stay.Source.EndpointKernel.two a a z * cov Q (w.centered Q) z) ρ₂ :=
    weighted ((Complex.continuous_conj.measurable.comp
      (ha.measurable.comp measurable_fst)).mul (ha.measurable.comp measurable_snd)) hu
      (w.field hs).regular.covariance.integral_prod_right
  have h₂ := second_test (w.field hs).regular hx hx ha ha hu
  rw [ProbabilityTheory.variance_eq_integral hm]
  change (∫ ω, (X ω-m)^2 ∂μ₀) ≤ _
  simp_rw [sq (X _ - _)]
  rw [← Real.norm_of_nonneg (integral_nonneg (fun ω => mul_self_nonneg (X ω - m))),
    ← Complex.norm_real,h₂]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hj.norm (hB.integrable.const_mul (price p ^2 * y.S^2)) ?_).trans ?_)
  · intro z
    dsimp only
    rw [norm_mul,massCost,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hB.bound (by positivity)
end Width

end Kernel
end Critical.Waves
end
