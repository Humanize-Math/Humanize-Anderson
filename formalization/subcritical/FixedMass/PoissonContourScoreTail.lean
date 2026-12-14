import FixedMass.PhysicalContourGaussianTail
import Mathlib.MeasureTheory.Function.L2Space

/-! The exceptional score set is the union of the Gaussian-coordinate
tail and the two physical rare-candidate count tails. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

def poissonContourScoreExceptional {Ω : Type*} (T N₀ N₁ : Ω → ℝ) (L B : ℝ) : Set Ω :=
  {p | L < |T p|} ∪ {p | B < N₀ p} ∪ {p | B < N₁ p}

theorem measurableSet_poissonContourScoreExceptional
    {Ω : Type*} [MeasurableSpace Ω] {T N₀ N₁ : Ω → ℝ}
    (hT : Measurable T) (hN₀ : Measurable N₀) (hN₁ : Measurable N₁) (L B : ℝ) :
    MeasurableSet (poissonContourScoreExceptional T N₀ N₁ L B) :=
  ((measurableSet_lt measurable_const hT.abs).union (measurableSet_lt measurable_const hN₀)).union
    (measurableSet_lt measurable_const hN₁)

theorem poissonContourScore_le_on_good_set
    {Ω : Type*} {T N₀ N₁ : Ω → ℝ} {L B Q K v : ℝ} (hv : 0 ≤ v) (hK : 0 ≤ K)
    {p : Ω} (hp : p ∉ poissonContourScoreExceptional T N₀ N₁ L B) :
    |T p|/v+Q+K*(N₀ p+N₁ p) ≤ L/v+Q+K*(2*B) := by
  have h₀ : |T p| ≤ L := le_of_not_gt fun h ↦ hp (Or.inl (Or.inl h))
  have h₁ : N₀ p ≤ B := le_of_not_gt fun h ↦ hp (Or.inl (Or.inr h))
  have h₂ : N₁ p ≤ B := le_of_not_gt fun h ↦ hp (Or.inr h)
  exact add_le_add (add_le_add_right (div_le_div_of_nonneg_right h₀ hv) Q)
    (mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans_eq (by ring)) hK)

theorem measureReal_poissonContourScoreExceptional_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T N₀ N₁ : Ω → ℝ} (hT : Measurable T) {v : ℝ≥0}
    (hLaw : μ.map T = gaussianReal 0 v) (hv : 0 < (v : ℝ))
    {V L B U₀ U₁ : ℝ} (hV : (v : ℝ) ≤ V) (hL : 0 ≤ L)
    (hN₀ : μ.real {p | B < N₀ p} ≤ U₀) (hN₁ : μ.real {p | B < N₁ p} ≤ U₁) :
    μ.real (poissonContourScoreExceptional T N₀ N₁ L B) ≤
      2*Real.exp (-(L^2/(2*V)))+U₀+U₁ := by
  have hTail : μ.real {p | L < |T p|} ≤ 2*Real.exp (-(L^2/(2*V))) := by
    have hMeas : MeasurableSet {t : ℝ | L < |t|} := measurableSet_lt measurable_const continuous_abs.measurable
    rw [show μ.real {p | L < |T p|} = (gaussianReal 0 v).real {t : ℝ | L < |t|} by
      rw [← hLaw,Measure.real_def,Measure.real_def,Measure.map_apply hT hMeas]
      rfl]
    exact measureReal_centeredGaussian_large_coordinate_le hv hV hL
  unfold poissonContourScoreExceptional
  exact (measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hTail hN₀)) hN₁)

/-- The two rare counts may have arbitrary dependence. Their deterministic
count bounds and the Gaussian second moment suffice for Cauchy–Schwarz. -/
theorem memLp_poissonContourScore
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T N₀ N₁ W₀ W₁ : Ω → ℝ} {v Q K : ℝ}
    (hT : MemLp T 2 μ) (hW₀ : MemLp W₀ 2 μ) (hW₁ : MemLp W₁ 2 μ)
    (hN₀ : Measurable N₀) (hN₁ : Measurable N₁)
    (hBound₀ : ∀ p, 0 ≤ N₀ p ∧ N₀ p ≤ W₀ p) (hBound₁ : ∀ p, 0 ≤ N₁ p ∧ N₁ p ≤ W₁ p) :
    MemLp (fun p ↦ |T p|/v+Q+K*(N₀ p+N₁ p)) 2 μ := by
  have hN₀' : MemLp N₀ 2 μ := hW₀.mono hN₀.aestronglyMeasurable (ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (hBound₀ p).1,Real.norm_of_nonneg ((hBound₀ p).1.trans (hBound₀ p).2)]
    exact (hBound₀ p).2)
  have hN₁' : MemLp N₁ 2 μ := hW₁.mono hN₁.aestronglyMeasurable (ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (hBound₁ p).1,Real.norm_of_nonneg ((hBound₁ p).1.trans (hBound₁ p).2)]
    exact (hBound₁ p).2)
  have hT' : MemLp (fun p ↦ |T p|) 2 μ := by simpa only [Real.norm_eq_abs] using hT.norm
  simpa only [div_eq_mul_inv,mul_comm (v⁻¹)] using
    ((hT'.const_mul v⁻¹).add (memLp_const Q)).add ((hN₀'.add hN₁').const_mul K)

end FixedMass
