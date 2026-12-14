import FixedMass.RareRoughPolyChart
import FixedMass.RareRoughPolyLimit
import FixedMass.PhysicalRoughWindowPoly

/-! Identification of the finite-window square bound with the local
suprema of the selected limiting smoothed kernel. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rareRoughCellLimitSupremum (η : ℝ) (F : Coordinates 4 → Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  sSup (range (fun y : Metric.closedBall x η × Coordinates 4 => F y.1.1 y.2))

set_option maxHeartbeats 1300000 in
theorem rareRoughCellLimit_physical_square_sum_le {I : Type*} [Fintype I] (x : I → Coordinates 4)
    {η M α C : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hα : 0 < α) (hC : 0 ≤ C)
    (hx : ∀ i, ‖x i‖ ≤ M) (hSep : Pairwise fun i j => 2*η ≤ dist (x i) (x j))
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (r ρ : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hρ : ∀ n, 0 < ρ n)
    (hGrid : ∀ n, 1/(N n:ℝ) ≤ ρ n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (hRel : Tendsto (fun n => ρ n/r n) atTop (𝓝 η))
    (z : ℕ → UnitTorus) (V : ℕ → UnitTorusOperator) (F : Coordinates 4 → Coordinates 4 → ℝ)
    (hLim : ∀ a b, Tendsto (fun n => physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
      (V n) (rareRoughCellProjection (r n) (z n) a) (rareRoughCellProjection (r n) (z n) b)) atTop (𝓝 (F a b)))
    (hWindow : ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N n) (z n) (r n) (ρ n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
          (V n) (unitCoarseGridCentre (N n) i))^2) ≤ C) :
    (∑ i, (rareRoughCellLimitSupremum η F (x i))^2) ≤ C := by
  obtain ⟨pick,hPick⟩ := exists_rareRoughCell_pick x hη hM hx hSep N hN r ρ hr hρ hGrid hr₀ hRel z
  let Y (i : I) := Metric.closedBall (x i) η × Coordinates 4
  letI (i : I) : Nonempty (Y i) := ⟨⟨⟨x i,Metric.mem_closedBall_self hη.le⟩,0⟩⟩
  let J (n : ℕ) := physicalRoughWindowCells (N n) (z n) (r n) (ρ n) M
  let X (n : ℕ) (i : Fin 4 → Fin (N n)) := physicalRoughKernelSupremum
    (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n) (V n) (unitCoarseGridCentre (N n) i)
  let Fₙ (i : I) (y : Y i) (n : ℕ) := physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
    (V n) (rareRoughCellProjection (r n) (z n) y.1.1) (rareRoughCellProjection (r n) (z n) y.2)
  have hF (i : I) (y : Y i) : 0 ≤ F y.1.1 y.2 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hLim _ _) (fun n => by
      unfold physicalRoughKernelEnvelope
      positivity)
  have hBound (i : I) (y : Y i) : ∀ᶠ n in atTop, Fₙ i y n ≤ X n (pick n i) := by
    filter_upwards [hPick] with n hn
    exact (physicalRoughKernelSupremum_le_iff (mul_pos hα (sq_pos_of_pos (hρ n))) (hρ n)
      (V n) (unitCoarseGridCentre (N n) (pick n i))).1 le_rfl _ (hn.2.2 i y.1.1 y.1.2) _
  have hData : ∀ᶠ n in atTop, Injective (pick n) ∧ (∀ i, pick n i ∈ J n) ∧
      (∀ i, 0 ≤ X n (pick n i)) ∧ (∑ j ∈ J n, (X n j)^2) ≤ C := by
    filter_upwards [hPick,hWindow] with n hn hw
    exact ⟨hn.1,hn.2.1,fun i => physicalRoughKernelSupremum_nonneg _ (hρ n) _ _,hw⟩
  exact rareRoughCellLimit_square_sum_le_of_injective_window
    (fun i (y : Y i) => F y.1.1 y.2) Fₙ J X pick hC hF (fun i y => hLim _ _) hBound hData

end FixedMass
