import FixedMass.PhysicalInitialQuadraticRate
import FixedMass.PhysicalInitialTruncationRate
import FixedMass.PhysicalInitialComparablePointMean
import FixedMass.PhysicalNonlinearGaussianFullRemainder
import FixedMass.PhysicalNonlinearScheduleGeometry

/-! At a noncomparable observation radius the genuine microscopic
truncation and quadratic corrections obey cell concentration. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem diagonalTensorTest_half_heat_eq_full {t : ℝ} (ht : 0 < t) (R : ℝ) (x y : UnitTorus) :
    let hτ : 0 < t/2 := div_pos ht (by norm_num)
    diagonalTensorTest (fun _ : Unit ↦ R^6)
      (fun _ ↦ unitCoarseResidualHeatTest (t/2) (unitTorusRealHeatBump hτ x))
      (fun _ ↦ unitCoarseResidualHeatTest (t/2) (unitTorusRealHeatBump hτ y)) =
    diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump ht x) (fun _ ↦ unitTorusRealHeatBump ht y) := by
  intro hτ
  have hB (a : UnitTorus) : unitCoarseResidualHeatTest (t/2) (unitTorusRealHeatBump hτ a) =
      unitTorusRealHeatBump ht a := by
    rw [unitCoarseResidualHeatTest_unitTorusRealHeatBump hτ.le hτ]
    exact unitTorusRealHeatBump_congr_time (add_pos_of_nonneg_of_pos hτ.le hτ) ht (by ring) a
  ext z
  simp only [diagonalTensorTest_apply,physicalCoarseTensorTest,ContinuousMap.coe_mk,hB,
    Fintype.sum_unique]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem physicalInitialFarPoint_centered_difference
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A ε R : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c) (hA : 0 < A)
    (hε : 0 < ε) (hR : 0 < R) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hClear : ε*(2*(φ.radius+3)) < 1) (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (hHeat : α*(c*ε)^2 ≤ α*R^2/2) (x y : UnitTorus) :
    let r := c*ε
    let hr := mul_pos hc hε
    let U := clampedScreeningInitial hA.le strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
    let V := ordinaryEffectivePath hm r U'.operator 0
    let μ := physicalScreeningProductLaw P L q
    let θ := α*R^2
    let hθ : 0 < θ := mul_pos hα (sq_pos_of_pos hR)
    let hτ : 0 < θ/2 := div_pos hθ (by norm_num)
    let Y p := R^6*(physicalHeatSmoothedKernel hθ (V p) (x,y)).re
    let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump hθ x) (fun _ ↦ unitTorusRealHeatBump hθ y)
    let Ψ := physicalResidualTensorTest (fun _ : Unit ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump hτ x) (fun _ ↦ unitTorusRealHeatBump hτ y)
      (fun _ ↦ θ/2) (fun _ ↦ θ/2) (α*r^2)
    let G (p : Ω × (Fin n → UnitTorusCandidate)) :=
      microscopicGaussianPairing φ W ε (coupling strength ε) ψ p.1
    let T (ω : Ω) := ∫ u, ψ u*physicalInitialTruncationError φ W A strength ε ω u
    let Q := physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hr
      (mul_pos hα (sq_pos_of_pos hr)) U) Ψ univ
    (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
    ∀ p, centeredKernelStatistic μ Y p-G p = T p.1+centeredKernelStatistic μ (Q ∘ Prod.fst) p := by
  intro r hr U U' V μ θ hθ hτ Y ψ Ψ G T Q hGap p
  let w (_ : Unit) := R^6
  let f (_ : Unit) := unitTorusRealHeatBump hτ x
  let k (_ : Unit) := unitTorusRealHeatBump hτ y
  let s (_ : Unit) := θ/2
  have hμ := measurePreserving_physicalScreeningProductLaw_fst P L q
  have hMeanT : (∫ ω, T ω ∂P) = 0 := by
    have hTform (ω : Ω) : T ω = R^6*(∫ u : UnitTorus,
        compactTorusHeat4 1 θ (x-u)*compactTorusHeat4 1 θ (y-u)*
        physicalInitialTruncationError φ W A strength ε ω u) := by
      simp only [T,diagonalTensorTest_apply,physicalCoarseTensorTest,ContinuousMap.coe_mk,Fintype.sum_unique,
        ψ,unitTorusRealHeatBump]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [mul_assoc])
    simp_rw [hTform]
    exact integral_initialTruncationHeatPoint_zero φ W hA hc hε hθ hClear strength R x y
  have hTmeas : Measurable T := by
    let F (p : Ω × UnitTorus) := ψ p.2*physicalInitialTruncationError φ W A strength ε p.1 p.2
    have hF : Measurable F := (ψ.continuous.measurable.comp measurable_snd).mul
      (measurable_physicalInitialTruncationError φ W A strength ε)
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hCenterT : centeredKernelStatistic μ (T ∘ Prod.fst) p = T p.1 := by
    rw [centeredKernelStatistic_comp_measurePreserving hμ T hTmeas,centeredKernelStatistic,hMeanT,sub_zero]
  have hInit := physicalInitialGaussianCandidateLaw_centered_identity hm hr hδ hα hA.le φ W strength hε C L q
    w f k s s (fun _ ↦ hHeat) (fun _ ↦ hHeat) hGap p
  have hKernel (E : UnitTorusOperator) : physicalMixedHeatTensorFunctional w f k s s
      (fun _ ↦ hτ.le) (fun _ ↦ hτ.le) E = R^6*(physicalHeatSmoothedKernel hθ E (x,y)).re := by
    have h := physicalMixedHeatTensorFunctional_pointKernel hτ hτ R x y E
    rw [physicalHeatSmoothedKernel_congr_time (add_pos hτ hτ) hθ (by ring) E x y] at h
    exact h
  have hψEq : diagonalTensorTest w (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
      (fun i ↦ unitCoarseResidualHeatTest (s i) (k i)) = ψ := diagonalTensorTest_half_heat_eq_full hθ R x y
  change centeredKernelStatistic μ (fun p ↦ physicalMixedHeatTensorFunctional w f k s s
    (fun _ ↦ hτ.le) (fun _ ↦ hτ.le) (V p)) p =
    microscopicGaussianPairing φ W ε (coupling strength ε)
      (diagonalTensorTest w (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
        (fun i ↦ unitCoarseResidualHeatTest (s i) (k i))) p.1+
    centeredKernelStatistic μ (fun p ↦ ∫ x,
      diagonalTensorTest w (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
        (fun i ↦ unitCoarseResidualHeatTest (s i) (k i)) x *
        physicalInitialTruncationError φ W A strength ε p.1 x) p+
    centeredKernelStatistic μ (Q ∘ Prod.fst) p at hInit
  simp only [hKernel,hψEq] at hInit
  change centeredKernelStatistic μ Y p = G p + centeredKernelStatistic μ (T ∘ Prod.fst) p + _ at hInit
  rw [hInit,hCenterT,add_assoc,add_sub_cancel_left]

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalInitialFarPoint_remainder_at_origin_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A J strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hc : 0 < c) (hA : 0 < A) (hJ : 0 < J) (hstrength : 0 < strength)
    (hS : 0 ≤ S) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ B M : ℝ, 0 ≤ B ∧ 0 < M ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {ε R z C : ℝ} (hε : 0 < ε) (hR : 0 < R) [Fact (0 < (1:ℝ)/R)],
      ε < 1 → logCutoff ε = L → ε*(2*(φ.radius+3)) < 1 → A*c^2 ≤ 1/8 →
      |C| * (c*ε)^2 ≤ 1/8 → (c*ε)^2*|C| ≤ S*(coupling strength ε)^2 →
      let r := c*ε
      let hr := mul_pos hc hε
      r ≤ R → r ≤ 1/2 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      2*Real.sqrt α ≤ 1/R → α*r^2 ≤ α*R^2/2 →
      0 < z → z ≤ 1 → L^(-(20:ℝ)) ≤ r/R →
      ∀ {k₀ : ℕ}, 1 ≤ k₀ → roughThreshold strength L k₀ ≤ z →
      ∀ {n : ℕ} (q : Fin n → ScreeningRadius),
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hA.le strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
      let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
      let V := ordinaryEffectivePath hm r U'.operator 0
      let hθ : 0 < α*R^2 := mul_pos hα (sq_pos_of_pos hR)
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      ∀ y : UnitTorus,
        let Y p := R^6*(physicalHeatSmoothedKernel hθ (V p) (0,y)).re
        let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
          (fun _ ↦ unitTorusRealHeatBump hθ 0) (fun _ ↦ unitTorusRealHeatBump hθ y)
        let G (p : Ω × (Fin n → UnitTorusCandidate)) :=
          microscopicGaussianPairing φ W ε (coupling strength ε) ψ p.1
        let u := 1+|Real.log (r/R)|+|Real.log z|
        μ.real {p | B*(u^4*(z/Real.sqrt L+z^2*(r/R)^2)+z^2*(r/R)^3) <
          |centeredKernelStatistic μ Y p-G p|} ≤ M*Real.exp (-(J*L*z^2)) := by
  obtain ⟨Bq,hBq,hQuad⟩ := eventually_measure_physicalInitialQuadraticPairing_rate
    hm hδ hδsmall hα hc (c₀ := 1) zero_lt_one hstrength hS hJ φ W
  obtain ⟨Bt,Mt,hBt,hMt,hTrunc⟩ := exists_measure_physicalInitialTruncationPairing_abs_gt_le φ W hA hc hstrength hJ
  obtain ⟨H,hH,hWeight⟩ := exists_physicalEarlyPointResidualTest_weighted_bound hα
  refine ⟨(Bt+Bq)*H,Mt+4,by positivity,by positivity,?_⟩
  filter_upwards [hQuad,eventually_ge_atTop (1:ℝ)] with L hQuad hL
  intro ε R z C hε hR _ hε₁ hLog hClear hSize hTerm hTerm' r hr hrR hrHalf hπ hTime hPer hHeat
    hz hz₁ hLower k₀ hk₀ hz₀ n q μ U U' V hθ hGap y Y ψ G u
  letI : Fact (0 < (1:ℝ)/r) := ⟨div_pos zero_lt_one hr⟩
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  obtain ⟨N,hN,hNLow,hNHigh,_⟩ := exists_nonlinear_interval_grid hr hα.le
    (a := 0) (b := 0) le_rfl (by rw [sub_self]; exact Real.log_nonneg (by norm_num))
    (by simpa only [Real.exp_zero,mul_one] using hrHalf)
    (by simpa only [Real.exp_zero,mul_one] using hπ)
    (by simpa only [Real.exp_zero,mul_one] using hTime)
  simp only [Real.exp_zero,mul_one] at hNLow hNHigh
  let θ := α*R^2
  let τ := θ/2
  let hτ : 0 < τ := div_pos hθ (by norm_num)
  let f (_ : Unit) := unitTorusRealHeatBump hτ 0
  let k (_ : Unit) := unitTorusRealHeatBump hτ y
  let w (_ : Unit) := R^6
  let s (_ : Unit) := τ
  let hCut := mul_pos hα (sq_pos_of_pos hr)
  let Ψ := physicalResidualTensorTest w f k s s (α*r^2)
  let T (ω : Ω) := ∫ x, ψ x*physicalInitialTruncationError φ W A strength ε ω x
  let Q := physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hr hCut U) Ψ univ
  let h0 : 0 ≤ n := Nat.zero_le n
  let q0 := q ∘ Fin.castLE h0
  let μ0 := physicalScreeningProductLaw P L q0
  have hΨ (a b : UnitTorus) : ‖Ψ (a,b)‖ ≤ (H/R^2)*coarsePolynomialWeight R a :=
    hWeight hR hPer hCut.le hHeat a b y
  have hψ (a : UnitTorus) : |ψ a| ≤ (H/R^2)*coarsePolynomialWeight R a := by
    change |diagonalTensorTest (fun _ : Fin 1 ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump hθ 0) (fun _ ↦ unitTorusRealHeatBump hθ y) a| ≤ _
    rw [← diagonalTensorTest_half_heat_eq_full hθ R 0 y,diagonalTensorTest_apply,← Real.norm_eq_abs]
    simpa only [physicalResidualTensorTest,sub_zero] using hWeight hR hPer (θ := 0) le_rfl hτ.le a a y
  let v := Bt*H*(z/Real.sqrt L+z^2*(r/R)^2)
  let a := Bq*H*(u^4*(z/Real.sqrt L+z^2*(r/R)^2)+z^2*(r/R)^3)
  have hT : μ.real {p | v < |T p.1|} ≤ Mt*Real.exp (-(J*L*z^2)) := by
    have h := hTrunc hε hε₁ hR hH hz hrR (hrHalf.trans (by norm_num)) hClear ψ hψ q
    simpa only [T,hLog,r,v] using h
  have hQM : Measurable Q := measurable_physicalKernelSourceCellPairing _
    (measurable_physicalQuadraticCorrectionKernel hm hr hCut U) Ψ univ
  have hQ : μ.real {p | a < |centeredKernelStatistic μ (Q ∘ Prod.fst) p|} ≤ 4*Real.exp (-(J*L*z^2)) := by
    let F : Ω × (Fin 0 → UnitTorusCandidate) → ℝ := Q ∘ Prod.fst
    have hProj := measurePreserving_screeningPrefixView P L h0 q
    have hPull := measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving hProj F
      (hQM.comp measurable_fst) a
    change μ.real {p | a < |centeredKernelStatistic μ (Q ∘ Prod.fst) p|} =
      μ0.real {p | a < |centeredKernelStatistic μ0 (Q ∘ Prod.fst) p|} at hPull
    rw [hPull]
    simpa only [r,one_mul] using hQuad hN hk₀ hA.le hε hR hε₁ hLog hClear hSize hTerm hTerm' hrR
      (hrHalf.trans (by norm_num)) hπ hTime hNLow hNHigh hz hz₁ (by simpa only [one_mul] using hLower) hz₀ q0 Ψ hH hΨ
  have hDifference (p : Ω × (Fin n → UnitTorusCandidate)) :
      centeredKernelStatistic μ Y p-G p = T p.1+centeredKernelStatistic μ (Q ∘ Prod.fst) p := by
    with_reducible exact
      physicalInitialFarPoint_centered_difference hm hδ hα hc hA hε hR φ W hClear strength C L q hHeat 0 y hGap p
  have hu : 1 ≤ u := (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hBudget : v+a ≤ (Bt+Bq)*H*(u^4*(z/Real.sqrt L+z^2*(r/R)^2)+z^2*(r/R)^3) := by
    have h := le_mul_of_one_le_left (show 0 ≤ z/Real.sqrt L+z^2*(r/R)^2 by positivity) (one_le_pow₀ (n := 4) hu)
    have h' := mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right (show 0 ≤ z^2*(r/R)^3 by positivity)))
      (mul_nonneg hBt hH.le)
    dsimp only [v,a]
    rw [add_mul (Bt) Bq,add_mul]
    exact add_le_add_right h' _
  have hSub : {p | (Bt+Bq)*H*(u^4*(z/Real.sqrt L+z^2*(r/R)^2)+z^2*(r/R)^3) <
        |centeredKernelStatistic μ Y p-G p|} ⊆
      {p | v+a < |T p.1+centeredKernelStatistic μ (Q ∘ Prod.fst) p|} := by
    intro p hp
    change (Bt+Bq)*H*(u^4*(z/Real.sqrt L+z^2*(r/R)^2)+z^2*(r/R)^3) <
      |centeredKernelStatistic μ Y p-G p| at hp
    rw [hDifference p] at hp
    exact hBudget.trans_lt hp
  have hUnion := measureReal_abs_add_gt_le (μ := μ) (fun p ↦ T p.1) (centeredKernelStatistic μ (Q ∘ Prod.fst)) v a
  exact (measureReal_mono hSub).trans (hUnion.trans ((add_le_add hT hQ).trans_eq (by rw [add_mul])))

end FixedMass
