import FixedMass.ScreeningCutoffLipschitz
import FixedMass.ScreeningPhysicalQuantitativeIMS

/-! A uniformly controlled finite periodic square partition for the
physical screening patches. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

private theorem unitGridCutoffs_exists : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ}, 0 < N → ∃ χ : (Fin 4 → Fin N) → C(UnitTorus, ℂ),
    (∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x))) ∧
    (∀ j x, conj (χ j x) = χ j x) ∧ (∀ x, ∑ j, χ j x ^ 2 = 1) ∧
    (∀ j, tsupport (χ j : UnitTorus → ℂ) ⊆ Metric.closedBall (unitScreeningGridCentre N j) (3 / (N : ℝ))) ∧
    (∀ x y, ∑ j, ‖χ j x - χ j y‖ ^ 2 ≤ C * (N : ℝ) ^ 2 * dist x y ^ 2) := by
  classical
  obtain ⟨B,hB,hDeriv⟩ := smoothTransition_deriv_uniform_bound
  have hPi : Real.pi ^ 2 < 36 := by
    have h := pow_lt_pow_left₀ (lt_of_le_of_lt Real.pi_le_four (by norm_num : (4 : ℝ) < 6)) Real.pi_pos.le
      (n := 2) (by decide)
    norm_num at h ⊢
    exact h
  let A := B * (2 * Real.pi * Real.sqrt 36) / (36 - Real.pi ^ 2)
  have hA : 0 ≤ A := div_nonneg (by positivity) (sub_nonneg.mpr hPi.le)
  let C := (8 * 7 ^ 4 : ℝ) * (4 * A) ^ 2
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro N hN
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  let r := (N : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr hN₀
  let φ (j : Fin 4 → Fin N) := unitCubeCutoff (unitScreeningGridCentre N j) r (Real.pi ^ 2) 36
  have hSmooth (j : Fin 4 → Fin N) : ContDiff ℝ ∞ (fun x => φ j (torusProjection4 1 x)) :=
    unitCubeCutoff_smooth _ _ _ _
  have hReal (j : Fin 4 → Fin N) (x : UnitTorus) : (↑((φ j x).re) : ℂ) = φ j x := rfl
  have hCover (x : UnitTorus) : 1 ≤ ∑ j, (φ j x).re ^ 2 := by
    obtain ⟨j,hj⟩ := unitScreeningGrid_cover hN x
    have hGauge : x ∈ unitGaugeCube (unitScreeningGridCentre N j) r (Real.pi ^ 2) := by
      have h := closedBall_subset_unitGaugeCube (unitScreeningGridCentre N j) hr
        (by positivity : 0 ≤ 1 / (N : ℝ)) hj
      rwa [one_div, ← show r = (N : ℝ)⁻¹ from rfl, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')] at h
    have hOne : φ j x = 1 := unitCubeCutoff_one_of_mem _ _ hPi hGauge
    have h := Finset.single_le_sum (f := fun i : Fin 4 → Fin N => (φ i x).re ^ 2)
      (fun i (_ : i ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ j)
    simpa only [hOne, Complex.one_re, one_pow] using h
  let χ := normalizedScreeningCutoff φ hCover
  have hSupp (j : Fin 4 → Fin N) : tsupport (φ j : UnitTorus → ℂ) ⊆
      Metric.closedBall (unitScreeningGridCentre N j) (3 / (N : ℝ)) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x h
    have hφ : φ j x ≠ 0 := h
    have hG : x ∈ unitGaugeCube (unitScreeningGridCentre N j) r 36 := by
      intro i
      by_contra hn
      exact hφ (unitCubeCutoff_zero_of_ge _ _ hPi (lt_of_not_ge hn).le)
    have hS := unitGaugeCube_subset_closedBall (unitScreeningGridCentre N j) hr (by norm_num : 0 ≤ (36 : ℝ)) hG
    have hRadius : r * Real.sqrt 36 / 2 = 3 / (N : ℝ) := by
      rw [show Real.sqrt (36 : ℝ) = 6 from by
        rw [← show (6 : ℝ) ^ 2 = 36 by norm_num, Real.sqrt_sq (by norm_num)]]
      simp only [r, div_eq_mul_inv]
      ring
    rwa [hRadius] at hS
  have hJ (j : Fin 4 → Fin N) (i : Fin 4) (x : UnitTorus) : ‖unitCutoffJet (φ j) i 1 x‖ ≤ A * (N : ℝ) := by
    have h := norm_unitCubeCutoff_jet_le (unitScreeningGridCentre N j) hr hPi (by norm_num : 0 ≤ (36 : ℝ)) hB hDeriv i x
    change ‖unitCutoffJet (φ j) i 1 x‖ ≤ A / r at h
    simpa only [r, div_inv_eq_mul] using h
  have hRaw (x y : UnitTorus) : ∑ j, ‖φ j x - φ j y‖ ^ 2 ≤
      (2 * 7 ^ 4 : ℝ) * (((4 * A) * (N : ℝ)) * dist x y) ^ 2 := by
    let S (z : UnitTorus) := Finset.univ.filter (fun j : Fin 4 → Fin N =>
      dist (unitScreeningGridCentre N j) z ≤ (3 : ℝ) / (N : ℝ))
    have hCount (z : UnitTorus) : (S z).card ≤ 7 ^ 4 := unitScreeningGrid_near_count hN 3 z
    let T := S x ∪ S y
    have hT : T.card ≤ 2 * 7 ^ 4 := (Finset.card_union_le _ _).trans
      ((add_le_add (hCount x) (hCount y)).trans_eq (by ring))
    have hZero (z : UnitTorus) (j : Fin 4 → Fin N) (h : j ∉ S z) : φ j z = 0 := by
      apply Classical.byContradiction
      intro hNZ
      have hMem : z ∈ Function.support (φ j : UnitTorus → ℂ) := hNZ
      have hB := Metric.mem_closedBall.mp (hSupp j (subset_closure hMem))
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [dist_comm] at hB⟩)
    let F (j : Fin 4 → Fin N) := ‖φ j x - φ j y‖ ^ 2
    have hFinite : ∑ j ∈ T, F j = ∑ j, F j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hX : j ∉ S x := fun h => hj (Finset.mem_union.mpr (Or.inl h))
      have hY : j ∉ S y := fun h => hj (Finset.mem_union.mpr (Or.inr h))
      simp [F,hZero x j hX, hZero y j hY]
    change (∑ j, F j) ≤ _
    rw [← hFinite]
    calc
      _ ≤ ∑ j ∈ T, (((4 * A) * (N : ℝ)) * dist x y) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := norm_unitTorusCutoff_sub_le_of_jet_bound (φ j) (hSmooth j)
          (mul_nonneg hA hN₀.le) (hJ j) x y
        rw [← mul_assoc] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (T.card : ℝ) * (((4 * A) * (N : ℝ)) * dist x y) ^ 2 := by simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (sq_nonneg _)
  refine ⟨χ, normalizedScreeningCutoff_smooth φ hCover hSmooth,
    normalizedScreeningCutoff_real φ hCover hReal, normalizedScreeningCutoff_square_sum φ hCover hReal,
    fun j => (normalizedScreeningCutoff_support φ hCover j).trans (hSupp j), ?_⟩
  intro x y
  have h := (normalizedScreeningCutoff_square_variation φ hCover hReal x y).trans
    (mul_le_mul_of_nonneg_left (hRaw x y) (by norm_num : 0 ≤ (4 : ℝ)))
  refine h.trans_eq ?_
  dsimp only [C]
  ring

/-- A square partition with support radius `w/8`, squared metric
variation of order `w⁻²`, and the corresponding squared jet bound. -/
theorem exists_physicalScreeningSquarePartition : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 →
    ∃ (N : ℕ) (χ : (Fin 4 → Fin N) → C(UnitTorus, ℂ))
      (_hχ : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x))),
      (∀ j x, conj (χ j x) = χ j x) ∧ (∀ x, ∑ j, χ j x ^ 2 = 1) ∧
      (∀ j, tsupport (χ j : UnitTorus → ℂ) ⊆ Metric.closedBall (unitScreeningGridCentre N j) (w / 8)) ∧
      (∀ x y, ∑ j, ‖χ j x - χ j y‖ ^ 2 ≤ (C / w ^ 2) * dist x y ^ 2) ∧
      (∀ x, ∑ j, ∑ i : Fin 4, ‖unitCutoffJet (χ j) i 1 x‖ ^ 2 ≤ 4 * (C / w ^ 2)) := by
  obtain ⟨C,hC,hGrid⟩ := unitGridCutoffs_exists
  refine ⟨C * 25 ^ 2, by positivity, ?_⟩
  intro w hw hw₁
  let N := ⌈24 / w⌉₊
  have hN₀ : 24 / w ≤ (N : ℝ) := Nat.le_ceil _
  have hN₁ : 0 < (N : ℝ) := (div_pos (by norm_num) hw).trans_le hN₀
  have hN : 0 < N := by exact_mod_cast hN₁
  have hNUpper : (N : ℝ) ≤ 25 / w := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 24 / w from by positivity)
    dsimp only [N]
    apply h.le.trans
    rw [div_add_one hw.ne', div_le_div_iff_of_pos_right hw]
    linarith only [hw₁]
  have hR : 3 / (N : ℝ) ≤ w / 8 := by
    rw [div_le_div_iff₀ hN₁ (by norm_num : (0 : ℝ) < 8)]
    have h := (div_le_iff₀ hw).1 hN₀
    nlinarith only [h]
  obtain ⟨χ,hχ,hReal,hPart,hSupp,hVariation⟩ := hGrid hN
  have hDiff (x y : UnitTorus) : ∑ j, ‖χ j x - χ j y‖ ^ 2 ≤ (C * 25 ^ 2 / w ^ 2) * dist x y ^ 2 := by
    refine (hVariation x y).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hPow := pow_le_pow_left₀ hN₁.le hNUpper 2
    rw [div_pow] at hPow
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hPow hC
  exact ⟨N,χ,hχ,hReal,hPart,fun j => (hSupp j).trans (Metric.closedBall_subset_closedBall hR),
    hDiff, screeningPartition_jet_square_le_of_variation χ hχ (by positivity) hDiff⟩

/-- Choose the manuscript's width multiplier from a bound on the
single free-correction moment. The physical one-step gap then requires
no additional cutoff or localization hypothesis. -/
theorem exists_physicalScreening_gap_of_kernelMoment_width_ge {δ M : ℝ} (hδ : 0 < δ) (hδSmall : 3 * δ ≤ 2)
    (hM : 0 ≤ M) : ∃ B : ℝ, 0 < B ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {m : ℝ} (hm : 0 < m) (q : ScreeningRadius)
        (U : ScreeningPotentialSection Ω) (c : Ω → UnitTorusCandidate) (hc : Measurable c) (sample : Ω),
      B * q.radius ≤ q.width → q.width ≤ 1 → q.delta = δ →
      freeCorrectionKernel_secondMoment m (q.radius ^ 2) ≤ M →
      (∀ j, ((c sample).2 j).2 ≤ 1) →
      (∀ t : UnitTorusDomain, (δ / q.radius ^ 2) * ‖(t : UnitTorusL2)‖ ^ 2 ≤
        (⟪(t : UnitTorusL2),screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) (U.operator sample) t⟫_ℂ).re) →
      ∀ u : UnitTorusDomain, (3 * δ / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2),screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2)
          ((U.advance m hm q c hc).operator sample) u⟫_ℂ).re := by
  obtain ⟨C,hC,hPart⟩ := exists_physicalScreeningSquarePartition
  let a := (4 + M / 2) * C / δ
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let B := Real.sqrt a + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBsq : (4 + M / 2) * C ≤ δ * B ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg a) (show Real.sqrt a ≤ B by dsimp only [B]; linarith) 2
    rw [Real.sq_sqrt ha] at h
    have := (div_le_iff₀ hδ).1 (show (4 + M / 2) * C / δ ≤ B ^ 2 from h)
    linarith only [this]
  refine ⟨B,hB,?_⟩
  intro Ω _ m hm q U c hc sample hWidth hWidth₁ hDelta hKernel hMarks hPre u
  have hWidth₀ : 0 < q.width := (mul_pos hB q.radius_pos).trans_le hWidth
  have hτ : 0 < q.radius ^ 2 := pow_pos q.radius_pos 2
  obtain ⟨N,χ,hχ,hReal,hSq,hSupp,hVariation,hJet⟩ := hPart hWidth₀ hWidth₁
  have hCoeff : 4 * (C / q.width ^ 2) + (C / q.width ^ 2) * freeCorrectionKernel_secondMoment m (q.radius ^ 2) / 2 ≤
      δ / q.radius ^ 2 := by
    have h₁ : 4 * (C / q.width ^ 2) + (C / q.width ^ 2) * freeCorrectionKernel_secondMoment m (q.radius ^ 2) / 2 ≤
        (4 + M / 2) * C / q.width ^ 2 := by
      calc
        _ ≤ 4 * (C / q.width ^ 2) + (C / q.width ^ 2) * M / 2 :=
          add_le_add_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKernel (div_nonneg hC (sq_nonneg _))) (by norm_num)) _
        _ = _ := by ring
    have hWidthSq : (B*q.radius)^2 ≤ q.width^2 :=
      pow_le_pow_left₀ (mul_nonneg hB.le q.radius_pos.le) hWidth 2
    have hA : 0 ≤ (4+M/2)*C := by positivity
    refine h₁.trans ((div_le_div_of_nonneg_left hA (sq_pos_of_pos (mul_pos hB q.radius_pos)) hWidthSq).trans ?_)
    rw [mul_pow,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hB)).2 hBsq) hτ.le
  have hError (v : UnitTorusL2) : screeningGradientError Finset.univ χ hχ v +
      (⟪v,screeningCorrectionDefect Finset.univ χ (freeCorrection m (q.radius ^ 2) hm hτ) v⟫_ℂ).re ≤
        (q.delta / q.radius ^ 2) * ‖v‖ ^ 2 := by
    rw [hDelta]
    exact (physicalScreenedOperator_IMS_error_le Finset.univ χ hχ hReal hSq hm hτ
      (div_nonneg hC (sq_nonneg _)) hVariation hJet v).trans
      (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _))
  have hPost := physicalScreeningAdvance_gap_of_cutoffs m hm q U c hc sample hWidth₀.le
    (hDelta.symm ▸ hδ) (hDelta.symm ▸ hδSmall) hMarks Finset.univ (unitScreeningGridCentre N) χ hχ hReal hSq
    (fun j _ => hSupp j) hError (fun v => by rw [hDelta]; exact hPre v) u
  simpa only [hDelta] using hPost

theorem exists_physicalScreening_gap_of_kernelMoment {δ M : ℝ} (hδ : 0 < δ) (hδSmall : 3 * δ ≤ 2)
    (hM : 0 ≤ M) : ∃ B : ℝ, 0 < B ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {m : ℝ} (hm : 0 < m) (q : ScreeningRadius)
        (U : ScreeningPotentialSection Ω) (c : Ω → UnitTorusCandidate) (hc : Measurable c) (sample : Ω),
      q.width = B * q.radius → q.width ≤ 1 → q.delta = δ →
      freeCorrectionKernel_secondMoment m (q.radius ^ 2) ≤ M →
      (∀ j, ((c sample).2 j).2 ≤ 1) →
      (∀ t : UnitTorusDomain, (δ / q.radius ^ 2) * ‖(t : UnitTorusL2)‖ ^ 2 ≤
        (⟪(t : UnitTorusL2),screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) (U.operator sample) t⟫_ℂ).re) →
      ∀ u : UnitTorusDomain, (3 * δ / q.radius ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2),screenedOperator m (q.radius ^ 2) hm (pow_pos q.radius_pos 2)
          ((U.advance m hm q c hc).operator sample) u⟫_ℂ).re := by
  obtain ⟨B,hB,h⟩ := exists_physicalScreening_gap_of_kernelMoment_width_ge hδ hδSmall hM
  refine ⟨B,hB,?_⟩
  intro Ω _ m hm q U c hc sample hWidth
  exact h hm q U c hc sample hWidth.ge

end FixedMass

