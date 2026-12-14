import FixedMass.PhysicalCovarianceAnchor
import FixedMass.CumulantWeightedTransport

/-! Diagonal approximation and strip-volume bound for the anchored
relative covariance in v9, §5.1. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev RelativeCoarseEndpoints := Fin 3 → UnitTorus

set_option maxHeartbeats 850000 in
private theorem dist_le_coarseDiameter (z : RelativeCoarseEndpoints) (j : Fin 3) :
    dist (z j) 0 ≤ uvVertexDiameter (Fin.cons 0 z) := by
  let w : Fin 4 → UnitTorus := Fin.cons 0 z
  change dist (w j.succ) (w 0) ≤ uvVertexDiameter w
  unfold uvVertexDiameter
  exact Finset.le_sup' (fun p : Fin 4 × Fin 4 ↦ dist (w p.1) (w p.2))
    (Finset.mem_univ (j.succ,0))

private theorem coarseDiameter_le_weight_mul {r : ℝ} (hr : 0 < r) (z : RelativeCoarseEndpoints) :
    uvVertexDiameter (Fin.cons 0 z) ≤ r * uvScaledExteriorWeight r 8 z := by
  let d := uvVertexDiameter (Fin.cons (α := fun _ ↦ UnitTorus) 0 z) / r
  have hd := div_nonneg (uvVertexDiameter_nonneg (Fin.cons (α := fun _ ↦ UnitTorus) 0 z)) hr.le
  have hBase : 1 ≤ 1 + d := le_add_of_nonneg_right hd
  have h : d ≤ (1+d)^8 := (le_add_of_nonneg_left zero_le_one).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hBase (show (1 : ℕ) ≤ 8 by decide))
  have hEq : r*d = uvVertexDiameter (Fin.cons 0 z) := by dsimp only [d]; field_simp
  rw [← hEq]
  exact mul_le_mul_of_nonneg_left h hr.le

theorem measurable_anchoredCoarseCovarianceTest (ψ : C(UnitTorus × UnitTorus, ℝ))
    (S : Set UnitTorus) (hS : MeasurableSet S) :
    Measurable (fun p : UnitTorus × RelativeCoarseEndpoints ↦ anchoredCoarseCovarianceTest ψ S p.1 p.2) := by
  have hx : Measurable (Prod.fst : UnitTorus × RelativeCoarseEndpoints → UnitTorus) := measurable_fst
  have hz (i : Fin 3) : Measurable (fun p : UnitTorus × RelativeCoarseEndpoints ↦ p.1 + p.2 i) :=
    hx.add ((measurable_pi_apply i).comp measurable_snd)
  have hP := (ψ.continuous.measurable.comp (hx.prodMk (hz 0))).mul
    (ψ.continuous.measurable.comp ((hz 1).prodMk (hz 2)))
  let E := Prod.fst ⁻¹' S ∩ (fun p : UnitTorus × RelativeCoarseEndpoints ↦ p.1 + p.2 1) ⁻¹' S
  have hE : MeasurableSet E := (hS.preimage hx).inter (hS.preimage (hz 1))
  have hEq : (fun p : UnitTorus × RelativeCoarseEndpoints ↦ anchoredCoarseCovarianceTest ψ S p.1 p.2) =
      E.indicator (fun p ↦ ψ (p.1,p.1+p.2 0) * ψ (p.1+p.2 1,p.1+p.2 2)) := by
    funext p
    by_cases h : p.1 ∈ S ∧ p.1 + p.2 1 ∈ S
    · have hp : p ∈ E := h
      simp only [anchoredCoarseCovarianceTest,if_pos h,indicator_of_mem hp]
    · have hp : p ∉ E := h
      simp only [anchoredCoarseCovarianceTest,if_neg h,indicator_of_not_mem hp]
  rw [hEq]
  exact hP.indicator hE

theorem abs_anchoredCoarseCovarianceTest_sub_diagonal_le
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K ψ)
    (x : UnitTorus) (z : RelativeCoarseEndpoints) :
    |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2| ≤
      (2*‖ψ‖*(K : ℝ)) * uvVertexDiameter (Fin.cons 0 z) := by
  let d := uvVertexDiameter (Fin.cons (α := fun _ ↦ UnitTorus) 0 z)
  let a := ψ (x,x+z 0)
  let b := ψ (x+z 1,x+z 2)
  let c := ψ (x,x)
  have hd : 0 ≤ d := uvVertexDiameter_nonneg _
  have hD₁ : dist (x,x+z 0) (x,x) ≤ d := by
    rw [Prod.dist_eq,dist_self,show dist (x+z 0) x = dist (z 0) 0 by
      simpa only [add_zero] using dist_add_left x (z 0) 0,max_eq_right dist_nonneg]
    exact dist_le_coarseDiameter z 0
  have hD₂ : dist (x+z 1,x+z 2) (x,x) ≤ d := by
    rw [Prod.dist_eq,show dist (x+z 1) x = dist (z 1) 0 by simpa only [add_zero] using dist_add_left x (z 1) 0,
      show dist (x+z 2) x = dist (z 2) 0 by simpa only [add_zero] using dist_add_left x (z 2) 0]
    exact max_le (dist_le_coarseDiameter z 1) (dist_le_coarseDiameter z 2)
  have h₁ : |a-c| ≤ (K : ℝ)*d := (hLip.dist_le_mul (x,x+z 0) (x,x)).trans
    (mul_le_mul_of_nonneg_left hD₁ K.coe_nonneg)
  have h₂ : |b-c| ≤ (K : ℝ)*d := (hLip.dist_le_mul (x+z 1,x+z 2) (x,x)).trans
    (mul_le_mul_of_nonneg_left hD₂ K.coe_nonneg)
  have hb : |b| ≤ ‖ψ‖ := ψ.norm_coe_le_norm _
  have hc : |c| ≤ ‖ψ‖ := ψ.norm_coe_le_norm _
  simp only [anchoredCoarseCovarianceTest,mem_univ,and_self,if_true]
  change |a*b-c^2| ≤ _
  rw [show a*b-c^2 = (a-c)*b + c*(b-c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₁ hb (abs_nonneg _) (by positivity))
    (mul_le_mul hc h₂ (abs_nonneg _) (by positivity))).trans_eq (by ring)

private theorem integrable_coarseProductBound {E : Type*} [NormedAddCommGroup E]
    {f : UnitTorus × RelativeCoarseEndpoints → E} (hF : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C) : Integrable f :=
  (integrable_const C).mono' hF (.of_forall hC)

private theorem norm_anchoredCoarseCovarianceTest_le (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus)
    (x : UnitTorus) (z : RelativeCoarseEndpoints) : ‖anchoredCoarseCovarianceTest ψ S x z‖ ≤ ‖ψ‖^2 := by
  unfold anchoredCoarseCovarianceTest
  split
  · rw [norm_mul,pow_two]
    exact mul_le_mul (ψ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · simpa only [norm_zero] using sq_nonneg ‖ψ‖

set_option maxHeartbeats 1300000 in
theorem anchoredCoarseCovariance_diagonal_error_of_integrated_test {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (ψ : C(UnitTorus × UnitTorus, ℝ))
    (hTest : ∀ z : RelativeCoarseEndpoints,
      (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
        A * uvVertexDiameter (Fin.cons 0 z))
    (Cov : RelativeCoarseEndpoints → ℂ) (hCov : Measurable Cov) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ z, ‖Cov z‖ ≤ D) :
    ‖(∫ x : UnitTorus, ∫ z : RelativeCoarseEndpoints, (anchoredCoarseCovarianceTest ψ univ x z : ℂ) * Cov z) -
      ((∫ x : UnitTorus, ψ (x,x)^2 : ℝ) : ℂ) * (∫ z, Cov z)‖ ≤
      (A*r) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖ := by
  let c := A*r
  let F (p : UnitTorus × RelativeCoarseEndpoints) := (anchoredCoarseCovarianceTest ψ univ p.1 p.2 : ℂ) * Cov p.2
  let d (x : UnitTorus) := ψ (x,x)^2
  let G (p : UnitTorus × RelativeCoarseEndpoints) := (d p.1 : ℂ) * Cov p.2
  let W (z : RelativeCoarseEndpoints) := (uvScaledExteriorWeight r 8 z) * ‖Cov z‖
  have hW : Measurable W := (uvScaledExteriorWeight_continuous (n := 3) r 8 1).measurable.mul hCov.norm
  obtain ⟨B,hB⟩ := (isCompact_range (uvScaledExteriorWeight_continuous (n := 3) r 8 1)).bddAbove
  have hW₀ (z : RelativeCoarseEndpoints) : 0 ≤ uvScaledExteriorWeight r 8 z :=
    zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  have hWI : Integrable W := (integrable_const (B*D)).mono' hW.aestronglyMeasurable (.of_forall fun z ↦ by
    dsimp only [W]
    rw [Real.norm_of_nonneg (mul_nonneg (hW₀ z) (norm_nonneg _))]
    exact mul_le_mul (hB (mem_range_self z)) (hBound z) (norm_nonneg _) ((hW₀ z).trans (hB (mem_range_self z))))
  have hFI : Integrable F := integrable_coarseProductBound
    (((Complex.continuous_ofReal.measurable.comp (measurable_anchoredCoarseCovarianceTest ψ univ MeasurableSet.univ)).mul
      (hCov.comp measurable_snd)).aestronglyMeasurable) fun p ↦ by
      dsimp only [F]
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul (norm_anchoredCoarseCovarianceTest_le ψ univ p.1 p.2) (hBound p.2) (norm_nonneg _) (sq_nonneg _)
  have hd : Continuous d := (ψ.continuous.comp (continuous_id.prodMk continuous_id)).pow 2
  have hGI : Integrable G := integrable_coarseProductBound
    ((((Complex.continuous_ofReal.comp hd).measurable.comp measurable_fst).mul (hCov.comp measurable_snd)).aestronglyMeasurable)
    fun p ↦ by
      simp only [G,norm_mul,Complex.norm_real,d,norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ψ.norm_coe_le_norm _) 2) (hBound p.2) (norm_nonneg _) (sq_nonneg _)
  have hGInt : (∫ p, G p) = (↑(∫ x, d x) : ℂ) * ∫ z, Cov z := by
    rw [← integral_complex_ofReal]
    exact integral_prod_mul (fun x ↦ (d x : ℂ)) Cov
  rw [← integral_prod F hFI,← hGInt]
  change ‖(∫ p, F p) - ∫ p, G p‖ ≤ _
  rw [← integral_sub hFI hGI]
  apply (norm_integral_le_integral_norm _).trans
  change (∫ p, ‖(F-G) p‖ ∂(volume : Measure UnitTorus).prod (volume : Measure RelativeCoarseEndpoints)) ≤ _
  rw [integral_prod_symm _ (hFI.sub hGI).norm]
  refine (integral_mono (hFI.sub hGI).norm.swap.integral_prod_left (hWI.const_mul c) ?_).trans_eq ?_
  · intro z
    change (∫ x, ‖F (x,z)-G (x,z)‖) ≤ c*W z
    simp only [F,G,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [integral_mul_const]
    have h' := mul_le_mul_of_nonneg_left (coarseDiameter_le_weight_mul hr z) hA
    exact (mul_le_mul_of_nonneg_right ((hTest z).trans h') (norm_nonneg _)).trans_eq (by dsimp only [c,W]; ring)
  · rw [integral_const_mul]

set_option maxHeartbeats 850000 in
theorem anchoredCoarseCovariance_diagonal_error {r : ℝ} (hr : 0 < r)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K ψ)
    (Cov : RelativeCoarseEndpoints → ℂ) (hCov : Measurable Cov) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ z, ‖Cov z‖ ≤ D) :
    ‖(∫ x : UnitTorus, ∫ z : RelativeCoarseEndpoints, (anchoredCoarseCovarianceTest ψ univ x z : ℂ) * Cov z) -
      ((∫ x : UnitTorus, ψ (x,x)^2 : ℝ) : ℂ) * (∫ z, Cov z)‖ ≤
      (2*‖ψ‖*(K : ℝ)*r) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖ := by
  haveI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  apply anchoredCoarseCovariance_diagonal_error_of_integrated_test hr (by positivity) ψ _ Cov hCov hD hBound
  intro z
  let a (x : UnitTorus) := ψ (x,x+z 0)
  let b (x : UnitTorus) := ψ (x+z 1,x+z 2)
  let d (x : UnitTorus) := ψ (x,x)^2
  have ha : Continuous a := ψ.continuous.comp (continuous_id.prodMk (continuous_id.add continuous_const))
  have hb : Continuous b := ψ.continuous.comp ((continuous_id.add continuous_const).prodMk (continuous_id.add continuous_const))
  have hd : Continuous d := (ψ.continuous.comp (continuous_id.prodMk continuous_id)).pow 2
  have hi : Integrable (fun x ↦ |a x*b x-d x|) (volume : Measure UnitTorus) :=
    ((ha.mul hb).sub hd).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [anchoredCoarseCovarianceTest,mem_univ,and_self,if_true]
  change (∫ x, |a x*b x-d x|) ≤ _
  let M := (2*‖ψ‖*(K : ℝ)) * uvVertexDiameter (Fin.cons 0 z)
  calc
    _ ≤ ∫ _x : UnitTorus, M := integral_mono hi (integrable_const M) (by
      intro x
      simpa only [anchoredCoarseCovarianceTest,mem_univ,and_self,if_true,a,b,d,M] using
        abs_anchoredCoarseCovarianceTest_sub_diagonal_le ψ hLip x z)
    _ = _ := by rw [integral_const, measureReal_univ_eq_one,one_smul]

set_option maxHeartbeats 1300000 in
theorem anchoredCoarseCovariance_strip_weight {r : ℝ} (hr : 0 < r)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (hS : MeasurableSet S)
    (Cov : RelativeCoarseEndpoints → ℂ) (hCov : Measurable Cov) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ z, ‖Cov z‖ ≤ D) (w : UnitTorus → ℝ) (hw : Integrable w)
    (hw₀ : ∀ x, 0 ≤ w x)
    (hTest : ∀ x ∈ S, ∀ z : RelativeCoarseEndpoints,
      ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤ w x) :
    ‖∫ x : UnitTorus, ∫ z : RelativeCoarseEndpoints, (anchoredCoarseCovarianceTest ψ S x z : ℂ) * Cov z‖ ≤
      (∫ x in S, w x) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖ := by
  let F (p : UnitTorus × RelativeCoarseEndpoints) := (anchoredCoarseCovarianceTest ψ S p.1 p.2 : ℂ) * Cov p.2
  let W (z : RelativeCoarseEndpoints) := uvScaledExteriorWeight r 8 z * ‖Cov z‖
  have hW : Measurable W := (uvScaledExteriorWeight_continuous (n := 3) r 8 1).measurable.mul hCov.norm
  obtain ⟨B,hB⟩ := (isCompact_range (uvScaledExteriorWeight_continuous (n := 3) r 8 1)).bddAbove
  have hW₁ (z : RelativeCoarseEndpoints) : 1 ≤ uvScaledExteriorWeight r 8 z := uvScaledExteriorWeight_one_le hr 8 z
  have hW₀ (z : RelativeCoarseEndpoints) : 0 ≤ uvScaledExteriorWeight r 8 z := zero_le_one.trans (hW₁ z)
  have hWI : Integrable W := (integrable_const (B*D)).mono' hW.aestronglyMeasurable (.of_forall fun z ↦ by
    dsimp only [W]
    rw [Real.norm_of_nonneg (mul_nonneg (hW₀ z) (norm_nonneg _))]
    exact mul_le_mul (hB (mem_range_self z)) (hBound z) (norm_nonneg _) ((hW₀ z).trans (hB (mem_range_self z))))
  have hFI : Integrable F := integrable_coarseProductBound
    (((Complex.continuous_ofReal.measurable.comp (measurable_anchoredCoarseCovarianceTest ψ S hS)).mul
      (hCov.comp measurable_snd)).aestronglyMeasurable) fun p ↦ by
      dsimp only [F]
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul (norm_anchoredCoarseCovarianceTest_le ψ S p.1 p.2) (hBound p.2) (norm_nonneg _) (sq_nonneg _)
  let G (p : UnitTorus × RelativeCoarseEndpoints) := S.indicator w p.1 * W p.2
  have hGI : Integrable G := (hw.indicator hS).mul_prod hWI
  rw [← integral_prod F hFI]
  refine (norm_integral_le_integral_norm F).trans ((integral_mono hFI.norm hGI ?_).trans_eq ?_)
  · intro p
    by_cases h : p.1 ∈ S ∧ p.1 + p.2 1 ∈ S
    · have h₀ : p.1 ∈ S := h.1
      simp only [F,G,anchoredCoarseCovarianceTest,if_pos h,indicator_of_mem h₀,norm_mul,Complex.norm_real]
      exact mul_le_mul (hTest p.1 h₀ p.2) (le_mul_of_one_le_left (norm_nonneg _) (hW₁ p.2)) (norm_nonneg _) (hw₀ p.1)
    · have hG₀ : 0 ≤ G p := mul_nonneg ((indicator_nonneg fun x _ ↦ hw₀ x) p.1)
        (mul_nonneg (hW₀ p.2) (norm_nonneg _))
      simpa only [F,anchoredCoarseCovarianceTest,if_neg h,Complex.ofReal_zero,zero_mul,norm_zero] using hG₀
  · rw [show (∫ p, G p) = (∫ x, S.indicator w x) * ∫ z, W z from integral_prod_mul _ _,integral_indicator hS]

set_option maxHeartbeats 700000 in
theorem variance_physicalCoarsePairing_strip_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r δ α B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπr : 2 * Real.pi * r ≤ 1)
    (hTime : 4 * (α * r ^ 2) ≤ 1) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (hS : MeasurableSet S) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let V := fun p ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let Cov := physicalRelativeCumulant μ ht (fun _ ↦ V) coarseCovarianceOrder
    ∀ {D : ℝ}, 0 ≤ D → (∀ z, ‖Cov z‖ ≤ D) → ∀ (w : UnitTorus → ℝ), Integrable w → (∀ x, 0 ≤ w x) →
    (∀ x ∈ S, ∀ z : RelativeCoarseEndpoints, ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤ w x) →
    variance (physicalFullKernelCellPairing ht V ψ S) μ ≤
      (∫ x in S, w x) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖ := by
  intro μ U hGap V ht Cov D hD hBound w hw hw₀ hTest
  have hCov : Measurable Cov := measurable_physicalRelativeCumulant μ ht _ _
    (fun _ f ↦ (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst)
  have h := variance_physicalCoarsePairing_eq_anchored hm hr hδ hα hB hε hr₁ hπr hTime φ W
    strength counterterm L q ψ S hS hGap
  have h' := congrArg norm h
  rw [Complex.norm_real,Real.norm_of_nonneg (variance_nonneg _ _)] at h'
  exact h'.trans_le (anchoredCoarseCovariance_strip_weight hr ψ S hS Cov hCov hD hBound w hw hw₀ hTest)

set_option maxHeartbeats 700000 in
theorem variance_physicalCoarsePairing_diagonal_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r δ α B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπr : 2 * Real.pi * r ≤ 1)
    (hTime : 4 * (α * r ^ 2) ≤ 1) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {K : ℝ≥0} (hLip : LipschitzWith K ψ) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let V := fun p ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let Cov := physicalRelativeCumulant μ ht (fun _ ↦ V) coarseCovarianceOrder
    ∀ {D : ℝ}, 0 ≤ D → (∀ z, ‖Cov z‖ ≤ D) →
    ‖(variance (physicalFullKernelCellPairing ht V ψ univ) μ : ℂ) -
      ((∫ x : UnitTorus, ψ (x,x)^2 : ℝ) : ℂ) * (∫ z, Cov z)‖ ≤
      (2*‖ψ‖*(K : ℝ)*r) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖ := by
  intro μ U hGap V ht Cov D hD hBound
  have hCov : Measurable Cov := measurable_physicalRelativeCumulant μ ht _ _
    (fun _ f ↦ (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst)
  rw [variance_physicalCoarsePairing_eq_anchored hm hr hδ hα hB hε hr₁ hπr hTime φ W
    strength counterterm L q ψ univ MeasurableSet.univ hGap]
  exact anchoredCoarseCovariance_diagonal_error hr ψ hLip Cov hCov hD hBound

set_option maxHeartbeats 700000 in
theorem variance_physicalCoarsePairing_diagonal_error_of_integrated_test
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r δ α B ε A : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπr : 2 * Real.pi * r ≤ 1)
    (hTime : 4 * (α * r ^ 2) ≤ 1) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (hA : 0 ≤ A)
    (hTest : ∀ z : RelativeCoarseEndpoints,
      (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
        A * uvVertexDiameter (Fin.cons 0 z)) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let V := fun p ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let Cov := physicalRelativeCumulant μ ht (fun _ ↦ V) coarseCovarianceOrder
    ∀ {D : ℝ}, 0 ≤ D → (∀ z, ‖Cov z‖ ≤ D) →
    ‖(variance (physicalFullKernelCellPairing ht V ψ univ) μ : ℂ) -
      ((∫ x : UnitTorus, ψ (x,x)^2 : ℝ) : ℂ) * (∫ z, Cov z)‖ ≤
      (A*r) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖ := by
  intro μ U hGap V ht Cov D hD hBound
  have hCov : Measurable Cov := measurable_physicalRelativeCumulant μ ht _ _
    (fun _ f ↦ (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst)
  rw [variance_physicalCoarsePairing_eq_anchored hm hr hδ hα hB hε hr₁ hπr hTime φ W
    strength counterterm L q ψ univ MeasurableSet.univ hGap]
  exact anchoredCoarseCovariance_diagonal_error_of_integrated_test hr hA ψ hTest Cov hCov hD hBound

end FixedMass
