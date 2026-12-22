import Critical.AlarmAnchor
import FixedMass.PhysicalCoarseMeshStripVariance

/-! Strip variances for the critical model. This transports the
geometric estimates of FixedMass.PhysicalCoarseMeshStripVariance to
a general stationary heat-smoothed field. -/
noncomputable section
namespace Critical.Shield.Alarm.Kernel
open FixedMass Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator} {t : ℝ} {ht : 0 < t} (k : Kernel μ V ht)

theorem one {r : ℝ} (hr : 0 < r) (ψ : C(UnitTorus × UnitTorus, ℝ))
    (S : Set UnitTorus) (hS : MeasurableSet S) (w : UnitTorus → ℝ)
    (hw : Integrable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hTest : ∀ x ∈ S, ∀ z : Fin 3 → UnitTorus, ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤ w x) :
    ProbabilityTheory.variance (physicalFullKernelCellPairing ht V ψ S) μ ≤
      (∫ x in S, w x) * ∫ z, uvScaledExteriorWeight r 8 z * ‖k.relative z‖ := by
  have he := congrArg norm (k.anchor ψ S hS)
  rw [Complex.norm_real,Real.norm_of_nonneg (ProbabilityTheory.variance_nonneg _ _)] at he
  exact he.trans_le (anchoredCoarseCovariance_strip_weight hr ψ S hS k.relative k.measurable
    k.cost_nonneg k.bounded w hw hw₀ hTest)

set_option maxHeartbeats 850000 in
theorem union {I : Type*} [Fintype I] {r : ℝ} (hr : 0 < r)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : I → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    (hDis : Pairwise (Disjoint on S)) :
    let Cov := k.relative
    ∀ (w : UnitTorus → ℝ), Integrable w → (∀ x, 0 ≤ w x) →
    (∀ x ∈ ⋃ i, S i, ∀ z : Fin 3 → UnitTorus, ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤ w x) →
    let bound := (∫ x in ⋃ i, S i, w x) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖
    ProbabilityTheory.variance (fun p ↦ ∑ i, physicalFullKernelCellPairing ht V ψ (S i) p) μ ≤ bound ∧
      (∑ i, ProbabilityTheory.variance (physicalFullKernelCellPairing ht V ψ (S i)) μ) ≤ bound := by
  intro Cov w hw hw₀ hTest bound
  have hUSet : MeasurableSet (⋃ i, S i) := MeasurableSet.iUnion hS
  have hRaw := k.one hr ψ
  have hEq : (fun p ↦ ∑ i, physicalFullKernelCellPairing ht V ψ (S i) p) =
      physicalFullKernelCellPairing ht V ψ (⋃ i, S i) := funext
        (sum_physicalFullKernelCellPairing_union ht V ψ S hS hDis)
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact hRaw (⋃ i, S i) hUSet w hw hw₀ hTest
  · have hI : (∫ x in ⋃ i, S i, w x) = ∑ i, ∫ x in S i, w x := by
      simpa only [tsum_fintype] using integral_iUnion hS hDis hw.integrableOn
    unfold bound
    rw [hI,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hRaw (S i) (hS i) w hw hw₀
      (fun x hx z ↦ hTest x (mem_iUnion.2 ⟨i,hx⟩) z)

set_option maxHeartbeats 1300000 in
theorem mesh : ∃ B₀ : ℝ, 0 ≤ B₀ ∧
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t : ℝ} {ht : 0 < t} (k : Kernel μ V ht)
      {n m s : ℕ} (_hn : 0 < n) (_hm : 0 < m) (_hs : 2*s ≤ m)
      {r ρ A : ℝ} [Fact (0 < (1 : ℝ)/r)] (_hr : 0 < r) (_hρ : 0 < ρ) (_hA : 0 ≤ A)
      (_hBox : 1/(n : ℝ) ≤ r) (_hN : 1/((n*m : ℕ) : ℝ) ≤ r)
        (ψ : C(UnitTorus × UnitTorus, ℝ))
        (_hψ : ∀ (x : UnitTorus) (z : Fin 3 → UnitTorus), ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤
          (A/r^4)*coarsePolynomialWeight r x),
      let Cov := k.relative
      let S (b : CoarseBoxIndex n) := physicalCoarseStripSource (m := m) (s := s) b
      let F (b : CoarseBoxIndex n) := physicalFullKernelCellPairing ht V ψ (S b)
      let bound := B₀*A*((s : ℝ)/(m : ℝ)) * ∫ z, uvScaledExteriorWeight ρ 8 z * ‖Cov z‖
      ProbabilityTheory.variance (fun p ↦ ∑ b, F b p) μ ≤ bound ∧ (∑ b, ProbabilityTheory.variance (F b) μ) ≤ bound := by
  obtain ⟨C₀,hC₀,hInt⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨8*(3:ℝ)^24*C₀,by positivity,?_⟩
  intro Z _ μ _ V t ht k n m s hn hm hs r ρ A _ hr hρ hA hBox hN ψ hψ Cov S F bound
  let w (x : UnitTorus) := (A/r^4)*coarsePolynomialWeight r x
  have hW : Integrable w := ((continuous_coarsePolynomialWeight (L := 1) r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _
  have hW₀ (x : UnitTorus) : 0 ≤ w x := mul_nonneg (by positivity) (coarsePolynomialWeight_nonneg _)
  have h := k.union hρ ψ S (fun b ↦ measurableSet_physicalCoarseStripSource b)
    (pairwiseDisjoint_physicalCoarseStripSource hn hm) w hW hW₀ (fun x _ z ↦ hψ x z)
  have hWt : (∫ x in ⋃ b, S b, w x) ≤ 8*(3:ℝ)^24*C₀*A*((s : ℝ)/(m : ℝ)) := by
    dsimp only [w,S,physicalCoarseStripSource]
    rw [integral_const_mul]
    have h₁ := integral_coarsePolynomialWeight_unitCoarseBoxStrip_le hn hm hs hr hBox hN
    have h₂ := mul_le_mul_of_nonneg_left (hInt hr) (show 0 ≤ 8*(3:ℝ)^24*(s : ℝ)/(m : ℝ) by positivity)
    exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)).trans_eq (by field_simp [hr.ne']; ring)
  have hC : 0 ≤ ∫ z, uvScaledExteriorWeight ρ 8 z * ‖Cov z‖ := integral_nonneg fun z ↦
    mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hρ 8 z)) (norm_nonneg _)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hWt hC),h.2.trans (mul_le_mul_of_nonneg_right hWt hC)⟩

end Critical.Shield.Alarm.Kernel

