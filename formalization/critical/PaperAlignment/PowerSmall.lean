import Critical.JointSmall
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Conditional probability to the same-order Lᵖ multiplier estimate.
A finite real order is used throughout. -/
noncomputable section
namespace Critical.Shield.Method.Cloud
open MeasureTheory Filter Set
open scoped ENNReal
set_option maxHeartbeats 450000

variable {Ω V : Type*} [m₀ : MeasurableSpace Ω] [NormedAddCommGroup V]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
  {E G S : Set Ω} {a b : ℝ} {Z : Ω → V} {p : ℝ≥0∞}

/-- On good values of the conditioning variables, the order p alone suffices. -/
theorem conditional_good (hm : m ≤ m₀)
    (hE : MeasurableSet[m₀] E) (hG : MeasurableSet[m] G) (ha : 0 ≤ a)
    (hc : ∀ x ∈ G, (μ[E.indicator (fun _ => (1:ℝ))|m]) x ≤ a)
    (hp : 0 < p.toReal) (hmZ : StronglyMeasurable[m] Z) (hz : MemLp Z p μ) :
    eLpNorm ((G ∩ E).indicator Z) p μ ≤
      ENNReal.ofReal (a ^ (p.toReal)⁻¹) * eLpNorm Z p μ := by
  letI : MeasurableSpace Ω := m₀
  obtain ⟨hp₀,hp₁⟩ := ENNReal.toReal_pos_iff.mp hp
  let F (x : Ω) := ‖Z x‖ ^ p.toReal
  let Y := E.indicator (fun _ => (1:ℝ))
  have hY : Integrable Y μ := (integrable_const _).indicator hE
  have hF : Integrable F μ := hz.integrable_norm_rpow hp₀.ne' hp₁.ne
  have hmF : StronglyMeasurable[m] F :=
    (hmZ.norm.measurable.pow_const p.toReal).stronglyMeasurable
  have he : G.indicator F * Y = (G ∩ E).indicator F := by
    funext x
    by_cases h : x ∈ G <;> by_cases he : x ∈ E <;> simp [Y,h,he]
  have hi : Integrable (G.indicator F * Y) μ := he.symm ▸ hF.indicator ((hm _ hG).inter hE)
  have he' := condExp_mul_of_stronglyMeasurable_left (hmF.indicator hG) hi hY
  have hn (x : Ω) : 0 ≤ F x := by unfold F; positivity
  have hb : (∫ x, ((G ∩ E).indicator F) x ∂μ) ≤ a * ∫ x, F x ∂μ := by
    rw [← he,← integral_condExp hm,← integral_const_mul]
    refine integral_mono_ae integrable_condExp (hF.const_mul a) ?_
    filter_upwards [he'] with x hx
    rw [hx,Pi.mul_apply,mul_comm a]
    by_cases h : x ∈ G
    · rw [indicator_of_mem h]
      exact mul_le_mul_of_nonneg_left (hc _ h) (hn _)
    rw [indicator_of_not_mem h,zero_mul]
    exact mul_nonneg (hn _) ha
  have hw : (fun x => ‖(G ∩ E).indicator Z x‖ ^ p.toReal) = (G ∩ E).indicator F := by
    funext x
    by_cases h : x ∈ G ∩ E
    · rw [indicator_of_mem h,indicator_of_mem h]
    rw [indicator_of_not_mem h,indicator_of_not_mem h,norm_zero,Real.zero_rpow hp.ne']
  rw [(hz.indicator ((hm _ hG).inter hE)).eLpNorm_eq_integral_rpow_norm hp₀.ne' hp₁.ne,
    hz.eLpNorm_eq_integral_rpow_norm hp₀.ne' hp₁.ne,hw,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _)]
  have he₀ : 0 ≤ ∫ x, F x ∂μ := integral_nonneg hn
  change _ ≤ ENNReal.ofReal (a ^ p.toReal⁻¹ * (∫ x, F x ∂μ) ^ p.toReal⁻¹)
  rw [←Real.mul_rpow ha he₀]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg (indicator_nonneg fun x _ => hn x)) hb (by positivity))

theorem conditional_bad (hS : MeasurableSet[m₀] S)
    (hp : 0 < p.toReal) (hz : AEStronglyMeasurable[m₀] Z μ) (hb : μ.real S ≤ b) :
    eLpNorm (S.indicator Z) p μ ≤
      ENNReal.ofReal (b ^ (2*p.toReal)⁻¹) * eLpNorm Z (2*p) μ := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS,mul_comm]
  have hq : p ≤ 2*p := by rw [two_mul];exact le_add_self
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hz.restrict).trans ?_
  refine mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_
  rw [Measure.restrict_apply_univ,ENNReal.toReal_mul,ENNReal.toReal_ofNat,
    show 1/p.toReal - 1/(2*p.toReal) = (2*p.toReal)⁻¹ by field_simp;ring]
  rw [←ENNReal.ofReal_rpow_of_nonneg (measureReal_nonneg.trans hb) (by positivity : 0 ≤ (2*p.toReal)⁻¹)]
  exact ENNReal.rpow_le_rpow
    (by simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ S)]
      using ENNReal.ofReal_le_ofReal hb) (by positivity)

theorem conditional_product (hm : m ≤ m₀)
    (hE : MeasurableSet[m₀] E) (ha : 0 ≤ a)
    (hc : μ.real {x | a < (μ[E.indicator (fun _ => (1:ℝ))|m]) x} ≤ b)
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hmZ : StronglyMeasurable[m] Z) (hz : MemLp Z p μ) :
    eLpNorm (E.indicator Z) p μ ≤
      ENNReal.ofReal (a ^ p.toReal⁻¹) * eLpNorm Z p μ +
      ENNReal.ofReal (b ^ (2*p.toReal)⁻¹) * eLpNorm Z (2*p) μ := by
  letI : MeasurableSpace Ω := m₀
  let S := {x | a < (μ[E.indicator (fun _ => (1:ℝ))|m]) x}
  have hS : MeasurableSet[m] S := measurableSet_lt measurable_const
    stronglyMeasurable_condExp.measurable
  have hs : MeasurableSet[m₀] S := hm _ hS
  have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  have he : E.indicator Z = (Sᶜ ∩ E).indicator Z + (S ∩ E).indicator Z := by
    funext x
    by_cases h : x ∈ S <;> by_cases h' : x ∈ E <;> simp [h,h']
  rw [he]
  refine (eLpNorm_add_le (hz.1.indicator (hs.compl.inter hE)) (hz.1.indicator (hs.inter hE)) hp).trans ?_
  exact add_le_add (conditional_good hm hE hS.compl ha
    (fun _ h => le_of_not_gt h) hp' hmZ hz) (conditional_bad (hs.inter hE) hp' hz.1
      ((measureReal_mono inter_subset_left).trans hc))

end Critical.Shield.Method.Cloud
