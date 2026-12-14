import FixedMass.RegionalScreenedKernelSlot
import FixedMass.CumulantIndependentSplit

/-! Fixed-order far clustering of the literal screened ordinary and marked
kernel. The two mechanisms are separation inside a slot and
independence of two groups of regional approximations. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

private theorem eLpNorm_le_probability_bound {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Measure Ξ} [IsProbabilityMeasure Q] {X : Ξ → ℂ} {b : ℝ} (k : ℕ)
    (hB : ∀ᵐ p ∂Q, ‖X p‖ ≤ b) :
    eLpNorm X k Q ≤ ENNReal.ofReal b := by
  have h := eLpNorm_le_of_ae_bound (p := (k : ℝ≥0∞)) hB
  simpa only [measure_univ,ENNReal.one_rpow,one_mul] using h

theorem exists_scaledScreenedCumulant_le_separated_groups {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r R M : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ M → ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      R + screeningScheduleInputReach q ≤ M →
      ∀ (marked : I → Bool) (a b : I → UnitTorus), (∀ i, dist (b i) (a i) ≤ R / (32 * Real.pi)) →
      ∀ S : Finset I, S.Nonempty → (∃ i, i ∉ S) →
      (∀ i ∈ S, ∀ j ∉ S, Disjoint (Metric.closedBall (a i) (M+ε*φ.radius))
        (Metric.closedBall (a j) (M+ε*φ.radius))) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ‖uvOrderedCumulant μ (fun i ↦ scaledScreenedKernelSlot hm hr hα (marked i) U (a i) (b i))‖ ≤
        B*Real.exp (-γ*(R/r)) := by
  classical
  obtain ⟨A,γ₁,hA,hγ₁,hDecay⟩ := exists_scaledScreenedKernelSlot_decay hm hδ hα
  obtain ⟨C,γ,hC,hγ,hError⟩ := exists_regionalScreenedKernelSlot_error (P := P) hm hδ hα
  let D := max A C
  have hD : 0 ≤ D := hA.trans (le_max_left _ _)
  let B₀ := (Fintype.card (I → Bool) : ℝ) * (cumulantWeightSum I * (C * D^(Fintype.card I - 1)))
  have hWeight := cumulantWeightSum_nonneg I
  refine ⟨B₀,γ,by dsimp only [B₀]; positivity,hγ,?_⟩
  intro n φ W Bclamp ε r R M hBclamp hε hr hr₁ hπr hTime hRadius hM strength counterterm L q hReach
    marked a b hPair S hS hS' hDis μ U hGap
  let X (i : I) := scaledScreenedKernelSlot hm hr hα (marked i) U (a i) (b i)
  let V (i : I) := regionalPointwiseScreening m hm hBclamp strength ε counterterm q (a i) R M U.bound
  let RMap (i : I) := regionalPointwiseInput φ W ε q (a i) R M
  let Y (i : I) := scaledScreenedKernelSlot hm hr hα (marked i) (V i) (a i) (b i) ∘ RMap i
  have hX (i : I) : Measurable (X i) := measurable_scaledScreenedKernelSlot hm hr hα (marked i) U (a i) (b i)
  have hY (i : I) : Measurable (Y i) :=
    (measurable_scaledScreenedKernelSlot hm hr hα (marked i) (V i) (a i) (b i)).comp
      (measurable_regionalPointwiseInput φ W ε q (a i) R M hM)
  have hYB (i : I) : ∀ᵐ p ∂μ, ‖Y i p‖ ≤ D := by
    filter_upwards [hGap] with p hp
    have hG : physicalScreeningGapAt m hm hr δ ((V i).operator (RMap i p)) :=
      regionalPointwiseScreening_gap φ W hm hr hBclamp strength ε counterterm q (a i) hM hReach p hp
    refine (hDecay hr hr₁ hπr hTime (marked i) (V i) (RMap i p) hG (a i) (b i)).trans ?_
    exact (mul_le_of_le_one_right hA
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ₁.le)
        (div_nonneg dist_nonneg hr.le)))).trans (le_max_left _ _)
  let d := C*Real.exp (-γ*(R/r))
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hR : 0 < R := (div_pos_iff_of_pos_right (by positivity : 0 < 32*Real.pi)).mp (hr.trans_le hRadius)
  have hdD : d ≤ D := (mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
      (div_nonneg hR.le hr.le)))).trans (le_max_right _ _)
  have hXY (i : I) : ∀ᵐ p ∂μ, ‖(X i-Y i) p‖ ≤ d := by
    filter_upwards [hGap] with p hp
    exact hError φ W hBclamp hr hr₁ hπr hTime hRadius hM strength ε counterterm q hReach
      (a i) (a i) (b i) (by rw [dist_self]; positivity) (hPair i) (marked i) p hp
  have hIndData := indepFun_regionalPointwiseInput_groups φ W hε L q
    (fun i : S ↦ a i.1) (fun j : {i // i ∉ S} ↦ a j.1)
    (fun _ ↦ R) (fun _ ↦ M) (fun _ ↦ R) (fun _ ↦ M)
    (fun _ ↦ hM) (fun _ ↦ hM) (fun _ ↦ hReach) (fun _ ↦ hReach) (fun i j ↦ hDis i.1 i.2 j.1 j.2)
  let read (p : ∀ i : S, RegionalPointwiseInput n (a i.1) M) (i : S) :=
    scaledScreenedKernelSlot hm hr hα (marked i.1) (V i.1) (a i.1) (b i.1) (p i)
  let read' (p : ∀ i : {i // i ∉ S}, RegionalPointwiseInput n (a i.1) M) (i : {i // i ∉ S}) :=
    scaledScreenedKernelSlot hm hr hα (marked i.1) (V i.1) (a i.1) (b i.1) (p i)
  have hRead : Measurable read := measurable_pi_lambda _ fun i ↦
    (measurable_scaledScreenedKernelSlot hm hr hα (marked i.1) (V i.1) (a i.1) (b i.1)).comp (measurable_pi_apply i)
  have hRead' : Measurable read' := measurable_pi_lambda _ fun i ↦
    (measurable_scaledScreenedKernelSlot hm hr hα (marked i.1) (V i.1) (a i.1) (b i.1)).comp (measurable_pi_apply i)
  have hInd : IndepFun (fun ω (i : S) ↦ Y i.1 ω) (fun ω (i : {i // i ∉ S}) ↦ Y i.1 ω) μ :=
    hIndData.comp hRead hRead'
  exact (norm_uvOrderedCumulant_le_of_indepFun_approximation X Y hX hY
    (fun i k ↦ MemLp.of_bound (hY i).aestronglyMeasurable D (hYB i))
    S hS hS' hInd hd hdD
    (fun i ↦ eLpNorm_le_probability_bound _ (hYB i)) (fun i ↦ eLpNorm_le_probability_bound _ (hXY i))).trans_eq
    (by dsimp only [B₀,d]; ring)

theorem exists_scaledScreenedCumulant_le_of_one_far_slot {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
      {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ξ),
      (∀ᵐ p ∂Q, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ (marked : I → Bool) (a b : I → UnitTorus) (i : I),
      ‖uvOrderedCumulant Q (fun j ↦ scaledScreenedKernelSlot hm hr hα (marked j) U (a j) (b j))‖ ≤
        B*Real.exp (-γ*(dist (a i) (b i)/r)) := by
  classical
  obtain ⟨A,γ,hA,hγ,hDecay⟩ := exists_scaledScreenedKernelSlot_decay hm hδ hα
  refine ⟨cumulantWeightSum I*A^Fintype.card I,γ,
    mul_nonneg (cumulantWeightSum_nonneg I) (pow_nonneg hA _),hγ,?_⟩
  intro Ξ _ Q _ r hr hr₁ hπr hTime U hGap marked a b i
  let e := Real.exp (-γ*(dist (a i) (b i)/r))
  let d (j : I) := if j = i then A*e else A
  let X (j : I) := scaledScreenedKernelSlot hm hr hα (marked j) U (a j) (b j)
  have hd (j : I) : 0 ≤ d j := by dsimp only [d]; split <;> positivity
  have hX (j : I) : Measurable (X j) := measurable_scaledScreenedKernelSlot hm hr hα (marked j) U (a j) (b j)
  have hXB (j : I) : ∀ᵐ p ∂Q, ‖X j p‖ ≤ d j := by
    filter_upwards [hGap] with p hp
    have h := hDecay hr hr₁ hπr hTime (marked j) U p hp (a j) (b j)
    by_cases hj : j = i
    · subst j
      simpa only [d,if_pos rfl,e] using h
    · refine h.trans ((mul_le_of_le_one_right hA
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
          (div_nonneg dist_nonneg hr.le)))).trans_eq (if_neg hj).symm)
  refine (norm_uvOrderedCumulant_le_of_slotLpBounds X hX d hd
    (fun j ↦ eLpNorm_le_probability_bound _ (hXB j))).trans_eq ?_
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  have hRest : (∏ j ∈ (Finset.univ : Finset I).erase i, d j) = A ^ (Fintype.card I - 1) := by
    rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i),← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ if_neg (Finset.mem_erase.mp hj).1
  rw [hRest,show d i = A*e from if_pos rfl]
  have hCard : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  calc
    _ = cumulantWeightSum I * A^((Fintype.card I-1)+1) * e := by rw [pow_succ]; ring
    _ = _ := by rw [show (Fintype.card I-1)+1 = Fintype.card I by omega]

end FixedMass
