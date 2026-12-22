import Critical.TransitArcLegIntegral

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 230000

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] {P : ProbabilityMeasure Ω}
  {m : Measure Γ} [IsFiniteMeasure m] {B A : ℝ} {F : Γ → Ω → ℂ}
local notation "μ₀" => (P : Measure Ω)

theorem slice_power_sq {Y : Γ → ℝ} (h : MemLp Y 2 m) (hn : ∀ x, 0 ≤ Y x) :
    (∫ x, Y x ∂m)^2 ≤ m.real univ * ∫ x, (Y x)^2 ∂m := by
  have he : MemLp (fun _ => (1:ℝ)) 2 m := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ => (1:ℝ)) (g:=Y) (.of_forall fun _ => zero_le_one) (.of_forall hn)
    (by simpa using he) (by simpa using h)
  simp only [one_mul,Real.rpow_two,one_pow,integral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow] at hh
  refine (pow_le_pow_left₀ (integral_nonneg hn) hh 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt measureReal_nonneg,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem slice_fourth (hm : Measurable (Function.uncurry F)) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : m.real univ ≤ B^2)
    (hh : ∀ᵐ x ∂m, Bound μ₀ 4 (F x) A)
    (hf : ∀ z, Integrable (fun x => ‖F x z‖^4) m) :
    Bound μ₀ 4 (fun z => Real.sqrt (∫ x, ‖F x z‖^2 ∂m)) (B*A) := by
  obtain ⟨hi,he⟩ := slice_power (by decide : (4:ℕ) ≠ 0) hm ha hh
  let V := fun z => Real.sqrt (∫ x, ‖F x z‖^2 ∂m)
  have hv : Measurable V := (hm.norm.pow_const 2).stronglyMeasurable.integral_prod_left'.measurable.sqrt
  have h₀ (z) : ‖V z‖^4 ≤ m.real univ*(∫ x, ‖F x z‖^4 ∂m) := by
    have hu : Measurable (fun x => ‖F x z‖^2) :=
      (hm.comp (measurable_id.prodMk measurable_const)).norm.pow_const _
    have hs := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr (by
      simpa only [← pow_mul] using hf z)
    unfold V
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),show 4=2*2 by rfl,pow_mul,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simpa only [← pow_mul] using slice_power_sq hs (fun _ => sq_nonneg _)
  have hj : Integrable (fun z => ‖V z‖^4) μ₀ :=
    (hi.const_mul (m.real univ)).mono' (hv.norm.pow_const 4).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact h₀ z)
  refine Bound.of_moment (by decide) (by positivity) hv.aestronglyMeasurable hj ?_
  refine (integral_mono hj (hi.const_mul (m.real univ)) h₀).trans ?_
  rw [integral_const_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans ?_
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ measureReal_nonneg hc 2).trans_eq
    (by ring)) (by positivity)

end Critical.LinearFlow.Meter
