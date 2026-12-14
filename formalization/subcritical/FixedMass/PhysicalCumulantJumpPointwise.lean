import FixedMass.PhysicalJumpLocalException
import FixedMass.CumulantRarePerturbation
import FixedMass.ScaledScreenedKernelLocalAgreement

/-! Fixed-order perturbation of the literal marked and ordinary slots
across the last screening jump. The prefix uses its original marginal law. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem uvOrderedCumulant_comp_measurePreserving
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} {f : Ξ → Ω}
    (hf : MeasurePreserving f μ P) (Y : I → Ω → ℂ) (hY : ∀ i, Measurable (Y i)) :
    uvOrderedCumulant μ (fun i ↦ Y i ∘ f) = uvOrderedCumulant P Y := by
  classical
  unfold uvOrderedCumulant
  refine Finset.sum_congr rfl fun p _ ↦ congrArg ((diagramPartitionWeight p : ℂ) * ·) ?_
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  let g (ω : Ω) := ∏ i : UVDependentBlock p b, Y i.1 ω
  have hg : Measurable g := Finset.measurable_prod _ fun i _ ↦ hY i.1
  change (∫ ω, g (f ω) ∂μ) = ∫ ω, g ω ∂P
  have h := integral_map hf.aemeasurable hg.aestronglyMeasurable
  rw [hf.map_eq] at h
  exact h.symm

private theorem scaledScreenedKernelSlot_reindex {Ξ : Type*} [MeasurableSpace Ξ]
    {m r α : ℝ} (hm : 0 < m) (hr : 0 < r) (hα : 0 < α) (marked : Bool)
    (U : ScreeningPotentialSection Ω) (f : Ξ → Ω) (hf : Measurable f) (x y : UnitTorus) (p : Ξ) :
    scaledScreenedKernelSlot hm hr hα marked (U.reindex f hf) x y p =
      scaledScreenedKernelSlot hm hr hα marked U x y (f p) := by
  cases marked <;> simp [scaledScreenedKernelSlot,scaledMarkedKernelSlot,scaledEffectiveKernelSlot,U.operator_reindex]

def physicalJumpExceptionBound (B L H a : ℝ) : ℝ :=
  (22*H)^4 * (((2*(1+2*B))^4 * L^2) * a + Real.exp (-((B/8)^4*L^2)))

theorem physicalJumpExceptionBound_nonneg {B L H a : ℝ} (ha : 0 ≤ a) :
    0 ≤ physicalJumpExceptionBound B L H a := by
  unfold physicalJumpExceptionBound
  positivity

set_option maxHeartbeats 1500000 in
theorem exists_scaledPhysicalScreenedCumulant_lastJump {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hCard : 0 < Fintype.card I) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp B ε H a : ℝ} (hBclamp : 0 ≤ Bclamp) (hB : 16 ≤ B) (hε : 0 < ε),
      max 1 (32 * Real.pi) ≤ H → 0 ≤ a →
      ∀ (strength counterterm L : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let q₀ := q ∘ Fin.castSucc
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let μ₀ := physicalScreeningProductLaw P L q₀
      let U₀ := physicalScreeningOnProduct m hm U q₀
      let U₁ := physicalScreeningOnProduct m hm U q
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5 * Q.delta} ≤ ENNReal.ofReal a →
      (∀ᵐ p ∂μ₀, physicalScreeningGapAt m hm hr δ (U₀.operator p)) →
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U₁.operator p)) →
      ∀ (marked : I → Bool) (x : I × Bool → UnitTorus),
      ‖uvOrderedCumulant μ (fun j ↦ scaledScreenedKernelSlot hm hr hα (marked j) U₁ (x (j,false)) (x (j,true))) -
        uvOrderedCumulant μ₀ (fun j ↦ scaledScreenedKernelSlot hm hr hα (marked j) U₀ (x (j,false)) (x (j,true)))‖ ≤
        C * (Real.exp (-γ*H) + (physicalJumpExceptionBound B L H a) ^ (1 / (Fintype.card I : ℝ))) := by
  obtain ⟨D,C₀,γ,hD,hC₀,hγ,hCompare⟩ := exists_scaledScreenedKernelSlot_local_agreement hm hδ hα
  let c := (2 : ℝ) ^ Fintype.card I * cumulantWeightSum I * (2*D) ^ (Fintype.card I - 1)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by positivity) (cumulantWeightSum_nonneg I)) (by positivity)
  let C := max C₀ (2*D)
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨c*C,γ,mul_nonneg hc hC,hγ,?_⟩
  intro n φ W Bclamp B ε H a hBclamp hB hε hH ha strength counterterm L q Q r hr q₀ U μ μ₀ U₀ U₁
    hr₁ hπr hTime hWidth hSmall hDelta hRare hGap₀ hGap₁ marked x
  let f := Prod.fst ∘ (screeningLastView (Ω := Ω) (n := n))
  have hf : MeasurePreserving f μ μ₀ := measurePreserving_screeningLastPrefixView P L q
  let U₀' := U₀.reindex f hf.measurable
  have hGap₀' : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U₀'.operator p) := by
    filter_upwards [hf.quasiMeasurePreserving.ae hGap₀] with p hp
    simpa only [U₀',U₀.operator_reindex] using hp
  let R := H*r
  have hπ : 0 < 32 * Real.pi := by positivity
  have hRH : r ≤ R / (32 * Real.pi) := by
    rw [le_div_iff₀ hπ,mul_comm r]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hH) hr.le
  have hRb : r / 2 ≤ R := by
    have hHalf : (1/2 : ℝ) ≤ 1 := by norm_num
    calc
      r / 2 = (1/2) * r := by ring
      _ ≤ H*r := mul_le_mul_of_nonneg_right (hHalf.trans ((le_max_left _ _).trans hH)) hr.le
  choose E hE hAgree hProb using fun j : I ↦
    exists_physicalLastJump_local_exception φ W hm hBclamp hB hε strength counterterm L q (x (j,false))
      (ENNReal.ofReal a) hWidth hSmall hDelta (by linarith only [hr₁, hr.le]) hRb hRare
  let X (j : I) := scaledScreenedKernelSlot hm hr hα (marked j) U₁ (x (j,false)) (x (j,true))
  let Y (j : I) := scaledScreenedKernelSlot hm hr hα (marked j) U₀' (x (j,false)) (x (j,true))
  let Y₀ (j : I) := scaledScreenedKernelSlot hm hr hα (marked j) U₀ (x (j,false)) (x (j,true))
  have hX (j : I) : Measurable (X j) := measurable_scaledScreenedKernelSlot hm hr hα (marked j) U₁ _ _
  have hY (j : I) : Measurable (Y j) := measurable_scaledScreenedKernelSlot hm hr hα (marked j) U₀' _ _
  have hYEq : Y = fun j ↦ Y₀ j ∘ f := by
    funext j p
    exact scaledScreenedKernelSlot_reindex hm hr hα (marked j) U₀ f hf.measurable _ _ p
  have hYP : uvOrderedCumulant μ Y = uvOrderedCumulant μ₀ Y₀ := by
    rw [hYEq]
    apply uvOrderedCumulant_comp_measurePreserving hf Y₀
    exact fun j ↦ measurable_scaledScreenedKernelSlot hm hr hα (marked j) U₀ _ _
  have hBor (j : I) : ∀ᵐ p ∂μ, ‖X j p‖ ≤ D ∧ ‖Y j p‖ ≤ D ∧
      (p ∉ E j → ‖X j p - Y j p‖ ≤ C₀*Real.exp (-γ*H)) := by
    filter_upwards [hGap₀',hGap₁] with p hp₀ hp₁
    have h := hCompare hr hr₁ hπr hTime hRH (marked j) U₁ U₀' p p hp₁ hp₀ (x (j,false)) (x (j,true))
    refine ⟨h.1,h.2.1,fun hp ↦ ?_⟩
    have hSame : ∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall (x (j,false)) R →
        U₀'.value (p,w) = U₁.value (p,w) := by
      apply ae_of_all
      intro w hw
      change U₀.value (f p,w) = U₁.value (p,w)
      rw [show U₁.value (p,w) = U₀.value (f p,w) - physicalScreeningLastJump m hm U q p w from
        physicalScreeningOnProduct_value_eq_prefix_sub_lastJump m hm U q p w, hAgree j p hp w hw,sub_zero]
    have h' := h.2.2 hSame
    rw [show R / Q.radius = H from mul_div_cancel_right₀ H hr.ne'] at h'
    exact h'
  have hProb' (j : I) : μ (E j) ≤ ENNReal.ofReal (physicalJumpExceptionBound B L H a) := by
    have h := hProb j
    rw [show R / Q.radius = H from mul_div_cancel_right₀ H hr.ne'] at h
    unfold physicalJumpExceptionBound
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _),
      ENNReal.ofReal_mul (by positivity)]
    exact h
  change ‖uvOrderedCumulant μ X - uvOrderedCumulant μ₀ Y₀‖ ≤ _
  rw [← hYP]
  have h := norm_uvOrderedCumulant_sub_le_of_small_exceptions X Y hX hY hCard hD (by positivity)
    (physicalJumpExceptionBound_nonneg ha) E hE hProb' (fun j ↦ (hBor j).mono (fun _ hp ↦ hp.1))
    (fun j ↦ (hBor j).mono (fun _ hp ↦ hp.2.1)) (fun j ↦ (hBor j).mono (fun _ hp ↦ hp.2.2))
  apply h.trans
  change c * (C₀ * Real.exp (-γ*H) + (2*D) * (physicalJumpExceptionBound B L H a) ^ _) ≤
    (c*C) * (Real.exp (-γ*H) + (physicalJumpExceptionBound B L H a) ^ _)
  rw [mul_assoc c C,mul_add C]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (physicalJumpExceptionBound_nonneg ha) _))) hc

end FixedMass
