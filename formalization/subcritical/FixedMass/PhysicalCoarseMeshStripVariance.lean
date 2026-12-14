import FixedMass.PhysicalCoarseMeshWeight
import FixedMass.PhysicalCoarseStripVariance

/-! The two unconditioned strip-variance bounds in the actual periodic
box split, with the weighted strip fraction and the physical Haar
powers already canceled. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalCoarseStripSource {n m s : ℕ} (b : CoarseBoxIndex n) : Set UnitTorus :=
  ⋃ i : CoarseStripIndex m s, unitCoarseGridSource (n*m) (unitCoarseBoxCellEquiv n m (b,i.1))

theorem measurableSet_physicalCoarseStripSource {n m s : ℕ} (b : CoarseBoxIndex n) :
    MeasurableSet (physicalCoarseStripSource (m := m) (s := s) b) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_unitCoarseGridSource _ _

theorem pairwiseDisjoint_physicalCoarseStripSource {n m s : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Pairwise (Disjoint on (physicalCoarseStripSource (n := n) (m := m) (s := s))) := by
  intro b c hbc
  apply disjoint_left.2
  intro x hx hx'
  obtain ⟨i,hi⟩ := mem_iUnion.1 hx
  obtain ⟨j,hj⟩ := mem_iUnion.1 hx'
  have hNe : unitCoarseBoxCellEquiv n m (b,i.1) ≠ unitCoarseBoxCellEquiv n m (c,j.1) :=
    fun h ↦ hbc (congrArg Prod.fst ((unitCoarseBoxCellEquiv n m).injective h))
  exact disjoint_left.1 ((unitCoarseGrid_partition (Nat.mul_pos hn hm)).1 hNe) hi hj

set_option maxHeartbeats 1300000 in
theorem exists_variance_physicalCoarseMeshStrip_union_and_sum_le :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m s : ℕ} (hn : 0 < n) (hm : 0 < m) (hs : 2*s ≤ m)
        {r ρ mass δ α B ε A : ℝ} [Fact (0 < (1 : ℝ)/r)]
        (hr : 0 < r) (hρ : 0 < ρ) (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α)
        (hB : 0 ≤ B) (hε : 0 < ε) (hA : 0 ≤ A) (hρ₁ : ρ ≤ 1) (hπρ : 2 * Real.pi * ρ ≤ 1)
        (hTime : 4 * (α * ρ ^ 2) ≤ 1) (hBox : 1/(n : ℝ) ≤ r) (hN : 1/((n*m : ℕ) : ℝ) ≤ r)
        (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        (strength C L : ℝ) {j : ℕ} (q : Fin j → ScreeningRadius)
        (ψ : C(UnitTorus × UnitTorus, ℝ))
        (hψ : ∀ (x : UnitTorus) (z : Fin 3 → UnitTorus), ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤
          (A/r^4)*coarsePolynomialWeight r x),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct mass hMass
        (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt mass hMass hρ δ (U.operator p)) →
      let V := fun p ↦ effectivePotential (cutoffGreen mass (ρ^2) hMass (pow_pos hρ 2)) (U.operator p)
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Cov := physicalRelativeCumulant μ ht (fun _ ↦ V) coarseCovarianceOrder
      ∀ {D : ℝ}, 0 ≤ D → (∀ z, ‖Cov z‖ ≤ D) →
      let S (b : CoarseBoxIndex n) := physicalCoarseStripSource (m := m) (s := s) b
      let F (b : CoarseBoxIndex n) := physicalFullKernelCellPairing ht V ψ (S b)
      let bound := B₀*A*((s : ℝ)/(m : ℝ)) * ∫ z, uvScaledExteriorWeight ρ 8 z * ‖Cov z‖
      variance (fun p ↦ ∑ b, F b p) μ ≤ bound ∧ (∑ b, variance (F b) μ) ≤ bound := by
  obtain ⟨C₀,hC₀,hInt⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨8*(3:ℝ)^24*C₀,by positivity,?_⟩
  intro Ω _ P _ n m s hn hm hs r ρ mass δ α B ε A _ hr hρ hMass hδ hα hB hε hA hρ₁ hπρ hTime hBox hN
    φ W strength C L j q ψ hψ μ U hGap V ht Cov D hD hCov S F bound
  let w (x : UnitTorus) := (A/r^4)*coarsePolynomialWeight r x
  have hW : Integrable w := ((continuous_coarsePolynomialWeight (L := 1) r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _
  have hW₀ (x : UnitTorus) : 0 ≤ w x := mul_nonneg (by positivity) (coarsePolynomialWeight_nonneg _)
  have h := variance_physicalCoarsePairing_strip_union_and_sum_le hMass hρ hδ hα hB hε hρ₁ hπρ hTime
    φ W strength C L q ψ S (fun b ↦ measurableSet_physicalCoarseStripSource b)
    (pairwiseDisjoint_physicalCoarseStripSource hn hm) hGap hD hCov w hW hW₀ (fun x _ z ↦ hψ x z)
  have hWt : (∫ x in ⋃ b, S b, w x) ≤ 8*(3:ℝ)^24*C₀*A*((s : ℝ)/(m : ℝ)) := by
    dsimp only [w,S,physicalCoarseStripSource]
    rw [integral_const_mul]
    have h₁ := integral_coarsePolynomialWeight_unitCoarseBoxStrip_le hn hm hs hr hBox hN
    have h₂ := mul_le_mul_of_nonneg_left (hInt hr) (show 0 ≤ 8*(3:ℝ)^24*(s : ℝ)/(m : ℝ) by positivity)
    exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)).trans_eq (by field_simp [hr.ne']; ring)
  have hC : 0 ≤ ∫ z, uvScaledExteriorWeight ρ 8 z * ‖Cov z‖ := integral_nonneg fun z ↦
    mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hρ 8 z)) (norm_nonneg _)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hWt hC),h.2.trans (mul_le_mul_of_nonneg_right hWt hC)⟩

end FixedMass
