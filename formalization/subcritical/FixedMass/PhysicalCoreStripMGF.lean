import FixedMass.PhysicalCoreStripCells
import FixedMass.CoreStripBoxMoments

/-! Finite core/strip MGF decomposition for the actual coarse kernel.
The only separation conditions concern the deterministic mesh boxes. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_of_abs_le_ae {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] {f : Ξ → ℝ} (hf : Measurable f) {b : ℝ}
    (hB : ∀ᵐ p ∂μ, |f p| ≤ b) : Integrable f μ :=
  (integrable_const b).mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hB)

private theorem abs_finset_sum_le_ae {Ξ K : Type*} [MeasurableSpace Ξ] [Fintype K]
    {μ : Measure Ξ} (f : K → Ξ → ℝ) (d : K → ℝ) (h : ∀ i, ∀ᵐ p ∂μ, |f i p| ≤ d i) :
    ∀ᵐ p ∂μ, |∑ i, f i p| ≤ ∑ i, d i := by
  filter_upwards [ae_all_iff.2 h] with p hp
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hp i)

set_option maxHeartbeats 2300000 in
theorem exists_log_mgf_physical_coarse_core_strip_and_moments_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r R M b : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r) (hM : 0 ≤ M),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ b → r / 2 + b*r ≤ R / (32 * Real.pi) →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      R + screeningScheduleInputReach q ≤ M →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ {I C : Type*} [Fintype I] [Fintype C] [Nonempty C] {J : C → Type*} [∀ c, Fintype (J c)],
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)),
      let G := I ⊕ Sigma J
      ∀ (K : G → Type*) [∀ j, Fintype (K j)] (cell : ∀ j, K j → PhysicalCoarseCell r ψ),
      Pairwise (Disjoint on (fun u : Sigma K ↦ (cell u.1 u.2).source)) →
      (∀ x, ∃ u : Sigma K, x ∈ (cell u.1 u.2).source) →
      let A (j : G) := ⋃ i, (cell j i).retainedRegion M ε φ
      Pairwise (Disjoint on (fun i : I ↦ A (.inl i))) →
      (∀ c, Pairwise (Disjoint on (fun j : J c ↦ A (.inr ⟨c,j⟩)))) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K₀ := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let V := fun p ↦ effectivePotential K₀ (U.operator p)
      let Apx (j : G) (p : Ω × (Fin n → UnitTorusCandidate)) :=
        ∑ i, (cell j i).regionalValue hM φ W hm hB hε hα hr strength counterterm L q b p
      let amp (j : G) := ∑ i, (cell j i).weight * B₀ * (2*b)^4 * r^2
      let err (j : G) := ∑ i, (cell j i).weight * B₀ * r^2 *
        (Real.exp (-γ*b) + (2*b)^4 * Real.exp (-γ*(R/r)))
      let d := 2*((∑ i : I, err (.inl i))+(∑ c, ∑ j : J c, err (.inr ⟨c,j⟩)))
      let Z := centeredKernelStatistic μ (physicalFullKernelCellPairing ht V ψ univ)
      let T (p : Ω × (Fin n → UnitTorusCandidate)) := ∑ i : I, centeredKernelStatistic μ (Apx (.inl i)) p
      let Y (j : Sigma J) (p : Ω × (Fin n → UnitTorusCandidate)) :=
        ∑ i, physicalFullKernelCellPairing ht V ψ (cell (.inr j) i).source p
      let Ysum (p : Ω × (Fin n → UnitTorusCandidate)) := ∑ j : Sigma J, Y j p
      let B (p : Ω × (Fin n → UnitTorusCandidate)) :=
        ∑ j : Sigma J, centeredKernelStatistic μ (Apx (.inr j)) p
      let Bsum : ℝ := ∑ c, ∑ j : J c, ∫ p, (centeredKernelStatistic μ (Apx (.inr ⟨c,j⟩)) p)^2 ∂μ
      (|Real.sqrt (variance Z μ) - Real.sqrt (variance T μ)| ≤ Real.sqrt (variance B μ)+d) ∧
      (variance B μ ≤ 2*variance Ysum μ + 2*d^2) ∧
      (Bsum ≤ 2*(∑ j : Sigma J, variance (Y j) μ)+2*d^2) ∧
      ∀ (u : ℝ) {h η : ℝ}, 2 < h →
      (∀ i : I, |(1-2/h)⁻¹*u| * (2*amp (.inl i)) ≤ η) →
      (∀ c (j : J c), |((Fintype.card C : ℝ)*(h*u))| * (2*amp (.inr ⟨c,j⟩)) ≤ η) →
      |h*u| * d ≤ η →
      Real.log (mgf Z μ u) ≤ u^2/2*Real.exp η *
        ((1-2/h)⁻¹ * variance T μ + ((Fintype.card C : ℝ)*h) * Bsum + h*d^2) := by
  obtain ⟨B₀,γ,hB₀,hγ,hCell⟩ := exists_physicalCoarseCell_regionalValue_bounds (P := P) hm hδ hα
  refine ⟨B₀,γ,hB₀,hγ,?_⟩
  intro n φ W B ε r R M b hB hε hr hM hr₁ hπr hTime hRadius hb hBoth strength counterterm L q hReach
    μ U hGap I C _ _ _ J _ ψ G K _ cell hDis hCover A hCoreSep hStripSep ht K₀ V Apx amp err d Z T Y Ysum BsumFn Bsum
  let F (j : G) (i : K j) := physicalFullKernelCellPairing ht V ψ (cell j i).source
  let F' (j : G) (i : K j) := (cell j i).regionalValue hM φ W hm hB hε hα hr strength counterterm L q b
  let raw (j : G) (p : Ω × (Fin n → UnitTorusCandidate)) := ∑ i, F j i p
  let a (j : G) (i : K j) := (cell j i).weight * B₀ * (2*b)^4 * r^2
  let k (j : G) (i : K j) := (cell j i).weight * B₀ * r^2 *
    (Real.exp (-γ*b) + (2*b)^4 * Real.exp (-γ*(R/r)))
  have hBounds (j : G) (i : K j) := hCell φ W hB hε hr hM hr₁ hπr hTime hRadius hb hBoth
    strength counterterm L q hReach hGap (cell j i)
  have hF (j : G) (i : K j) : Measurable (F j i) := measurable_physicalFullKernelCellPairing ht V
    (measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2)) ψ (cell j i).source
  have hF' (j : G) (i : K j) : Measurable (F' j i) :=
    (cell j i).measurable_regionalValue hM φ W hm hB hε hα hr strength counterterm L q b
  have hRaw (j : G) : Measurable (raw j) := Finset.measurable_sum _ fun i _ ↦ hF j i
  have hApx (j : G) : Measurable (Apx j) := Finset.measurable_sum _ fun i _ ↦ hF' j i
  have ha (j : G) (i : K j) : 0 ≤ a j i := by have hw := (cell j i).weight_nonneg; dsimp only [a]; positivity
  have hk (j : G) (i : K j) : 0 ≤ k j i := by have hw := (cell j i).weight_nonneg; dsimp only [k]; positivity
  have hAmp (j : G) : 0 ≤ amp j := Finset.sum_nonneg fun i _ ↦ ha j i
  have hErr (j : G) : 0 ≤ err j := Finset.sum_nonneg fun i _ ↦ hk j i
  have hBoxA (j : G) : ∀ᵐ p ∂μ, |Apx j p| ≤ amp j := abs_finset_sum_le_ae _ _ fun i ↦ (hBounds j i).1
  have hBoxE (j : G) : ∀ᵐ p ∂μ, |raw j p - Apx j p| ≤ err j := by
    simpa only [raw,Apx,← Finset.sum_sub_distrib] using
      abs_finset_sum_le_ae (fun i p ↦ F j i p - F' j i p) (k j) (fun i ↦ (hBounds j i).2)
  have hIntRaw (j : G) : Integrable (raw j) μ := by
    have hInt₁ := integrable_of_abs_le_ae (hApx j) (hBoxA j)
    have hInt₂ := integrable_of_abs_le_ae ((hRaw j).sub (hApx j)) (hBoxE j)
    exact (hInt₂.add hInt₁).congr (.of_forall fun p ↦ sub_add_cancel _ _)
  have hIndX : iIndepFun (fun i : I ↦ Apx (.inl i)) μ :=
    iIndepFun_physicalCoarseCell_regionalBoxSums (fun i : I ↦ cell (.inl i)) hM φ W hm hB hε hα hr
      strength counterterm L q b hCoreSep
  have hIndY (c : C) : iIndepFun (fun j : J c ↦ Apx (.inr ⟨c,j⟩)) μ :=
    iIndepFun_physicalCoarseCell_regionalBoxSums (fun j : J c ↦ cell (.inr ⟨c,j⟩)) hM φ W hm hB hε hα hr
      strength counterterm L q b (hStripSep c)
  have hRawEq : physicalFullKernelCellPairing ht V ψ univ = fun p ↦ (∑ i : I, raw (.inl i) p) +
      (∑ c, ∑ j : J c, raw (.inr ⟨c,j⟩) p) := by
    funext p
    have h := sum_physicalFullKernelCellPairing_partition ht V ψ
      (fun a : Sigma K ↦ (cell a.1 a.2).source) (fun a ↦ (cell a.1 a.2).measurable_source) hDis hCover p
    rw [Fintype.sum_sigma,Fintype.sum_sum_type,Fintype.sum_sigma] at h
    simpa only [raw,F,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ] using h.symm
  have hZEq : Z = fun p ↦ (∑ i : I, centeredKernelStatistic μ (raw (.inl i)) p) +
      (∑ c, ∑ j : J c, centeredKernelStatistic μ (raw (.inr ⟨c,j⟩)) p) := by
    funext p
    dsimp only [Z,centeredKernelStatistic]
    rw [hRawEq]
    rw [integral_add (integrable_finset_sum _ (fun i _ ↦ hIntRaw (.inl i)))
      (integrable_finset_sum _ (fun c _ ↦ integrable_finset_sum _ (fun j _ ↦ hIntRaw (.inr ⟨c,j⟩)))),
      integral_finset_sum _ (fun i _ ↦ hIntRaw (.inl i)),
      integral_finset_sum _ (fun c _ ↦ integrable_finset_sum _ (fun j _ ↦ hIntRaw (.inr ⟨c,j⟩)))]
    simp_rw [integral_finset_sum _ (fun j _ ↦ hIntRaw (.inr ⟨_,j⟩)), Finset.sum_sub_distrib]
    abel
  have hVar := coreStrip_moments_of_localization (fun i : I ↦ raw (.inl i)) (fun i : I ↦ Apx (.inl i))
    (fun j : Sigma J ↦ raw (.inr j)) (fun j : Sigma J ↦ Apx (.inr j))
    (fun _ ↦ hRaw _) (fun _ ↦ hApx _) (fun _ ↦ hRaw _) (fun _ ↦ hApx _)
    (fun _ ↦ amp _) (fun _ ↦ err _) (fun _ ↦ amp _) (fun _ ↦ err _)
    (fun _ ↦ hErr _) (fun _ ↦ hErr _) (fun _ ↦ hBoxA _) (fun _ ↦ hBoxA _)
    (fun _ ↦ hBoxE _) (fun _ ↦ hBoxE _)
  dsimp only at hVar
  simp_rw [Fintype.sum_sigma] at hVar
  have hd : 8*(∑ c, ∑ j : J c, err (.inr ⟨c,j⟩))^2 ≤ 2*d^2 := by
    let a := ∑ i : I, err (.inl i)
    let b := ∑ c, ∑ j : J c, err (.inr ⟨c,j⟩)
    have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hErr (.inl i)
    have hb : 0 ≤ b := Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun j _ ↦ hErr (.inr ⟨c,j⟩)
    change 8*b^2 ≤ 2*(2*(a+b))^2
    nlinarith only [sq_nonneg a,mul_nonneg ha hb]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hZEq]
    simpa only [BsumFn,Y,Ysum,Fintype.sum_sigma] using hVar.1
  · simpa only [BsumFn,Y,Ysum,Fintype.sum_sigma] using hVar.2.1.trans (add_le_add_left hd _)
  · simpa only [Bsum,Y,Fintype.sum_sigma] using hVar.2.2.trans (add_le_add_left hd _)
  intro u h η hh hTiltX hTiltY hTiltE
  rw [hZEq]
  exact log_mgf_centered_box_localization_le (fun i : I ↦ raw (.inl i)) (fun i : I ↦ Apx (.inl i))
    (fun c (j : J c) ↦ raw (.inr ⟨c,j⟩)) (fun c (j : J c) ↦ Apx (.inr ⟨c,j⟩))
    (fun _ ↦ hRaw _) (fun _ ↦ hApx _) (fun _ _ ↦ hRaw _) (fun _ _ ↦ hApx _) hIndX hIndY
    (fun _ ↦ amp _) (fun _ ↦ err _) (fun _ _ ↦ amp _) (fun _ _ ↦ err _)
    (fun _ ↦ hAmp _) (fun _ ↦ hErr _) (fun _ _ ↦ hAmp _) (fun _ _ ↦ hErr _)
    (fun _ ↦ hBoxA _) (fun _ _ ↦ hBoxA _) (fun _ ↦ hBoxE _) (fun _ _ ↦ hBoxE _)
    u hh hTiltX hTiltY hTiltE

end FixedMass
