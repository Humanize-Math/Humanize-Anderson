import Critical.AlarmPatches

/-! Exact periodic tiling and colour assignment for the projected
statistic. Both strip variances are transported through the same
bijection of coloured boxes, without a loss in the interior variance. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {t : ℝ} {ht : 0 < t} {V : Z → UnitTorusOperator}
  {ψ : C(UnitTorus × UnitTorus,ℝ)} {ρ D M E r A : ℝ}

def Breakdown (μ : Measure Z) (F : Z → ℝ) (A B v : ℝ) : Prop :=
  ∃ b : Blocks μ (9^4-1) F, b.B ≤ A ∧ b.d ≤ B ∧
    max (ProbabilityTheory.variance b.strip μ) b.cost ≤ v

def strip_control (μ : Measure Z) (V : Z → UnitTorusOperator) (ht : 0 < t)
    (ψ : C(UnitTorus × UnitTorus,ℝ)) (n m s : ℕ) (v : ℝ) : Prop :=
  let Y := Tile.stripe (n := n) V ht ψ m s
  ProbabilityTheory.variance (fun z => ∑ a, Y a z) μ ≤ v ∧
    (∑ a, ProbabilityTheory.variance (Y a) μ) ≤ v

namespace Patches
variable [IsProbabilityMeasure μ] {n m s : ℕ} (p : Patches μ V ht ψ ρ D M E)

include p in
theorem extract (φ : UnitTorusMollifier) (hn : 0 < n) (hm : 0 < m)
    (hN : 1/((n*m:ℕ):ℝ) ≤ ρ) (hr : 0 < r) (hρ : ρ ≤ r) (hA : 0 ≤ A)
    (hψ : ∀ x y, ‖ψ (x,y)‖ ≤ (A/r^2)*coarsePolynomialWeight r x)
    (hD : 0 ≤ D) (hs : D ≤ (s:ℝ)/((n*m:ℕ):ℝ)) (hu : D ≤ 1/(n:ℝ))
    {a b v : ℝ} (ha : 2*((3:ℝ)^6*(A/r^2)*(m:ℝ)^4*M) ≤ a)
    (hb : 2*((∑ u, physicalCoarseMeshPairWeight (n*m) r A u)*E) ≤ b)
    (hv : strip_control μ V ht ψ n m s v) :
    Breakdown μ (centeredKernelStatistic μ (physicalFullKernelCellPairing ht V ψ univ))
      a b (2*v+2*b^2) := by
  let w := physicalCoarseMeshPairWeight (n*m) r A
  have hw : ∀ k, 0 ≤ w k := physicalCoarseMeshPairWeight_nonneg _ _ hA
  have hwψ := physicalCoarseMeshPairWeight_test_le (Nat.mul_pos hn hm) hr hρ hN hA ψ hψ
  obtain ⟨c,hDis,hCov,hX,hY⟩ :=
    exists_unitCoarseCoreStripCells (M := D) (ε := 0) hn hm hN φ
      (by simpa using hD) (by simpa using hs) (by simpa using hu) ψ w hw hwψ
  let idx := coarseCoreStripGridIndex c m s
  let G := CoarseCoreStripBoxes c
  let K := CoarseCoreStripCells (c := c) m s
  let cell (j : G) (i : K j) :=
    unitCoarseCell (Nat.mul_pos hn hm) hN ψ (idx ⟨j,i⟩) (w (idx ⟨j,i⟩)) (hw _) (hwψ _)
  have hc : 0 ≤ a := by
    have := p.size
    exact le_trans (by positivity) ha
  have ha' (j : G) : (∑ i, (cell j i).weight*M) ≤ a/2 := by
    rw [← Finset.sum_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sum_coarseCoreStripCells_physicalCoarseMeshPairWeight_le (s := s) (r := r) hA c j)
      p.size) (by norm_num)).trans ha
  have hb' : 2*(∑ j, ∑ i, (cell j i).weight*E) ≤ b := by
    simp only [← Finset.sum_mul]
    exact (congrArg (fun u => 2*(u*E))
      (sum_coarseCoreStripCells_physicalCoarseMeshPairWeight_eq (s := s) r A c)).trans_le hb
  simp only [PhysicalCoarseCell.retainedRegion,zero_mul,add_zero] at hX hY
  let d := p.boxes (K := K) cell hc hDis hCov hX hY ha' hb'
  have hy : ∀ j, d.full (.inr j) = Tile.stripe V ht ψ m s (Tile.forget c j) :=
    Tile.sum_stripe (s := s) c hn hm V ht ψ
  obtain ⟨hv₁,hv₂⟩ := Tile.stripe_variance c (Y := fun j => d.full (.inr j)) hy hv.1 hv.2
  let e : Fin (9^4-1+1) ≃ CoarseColour := Equiv.refl _
  exact ⟨d.blocks e,le_rfl,le_rfl,d.strip_control e hv₁ hv₂⟩

end Patches
end Critical.Shield.Alarm
