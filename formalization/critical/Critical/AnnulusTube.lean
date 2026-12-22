import Critical.AnnulusWindowMove

/-! Spatial restriction to the physical cube neighborhood and to all
noise slots up to the current level. No component is introduced later. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularTubeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}





variable {Γ : Type} [MeasurableSpace Γ] {S : Γ → Set UnitTorus}


variable {x y : UnitTorus} {R s : ℝ} {l : ℕ}

def tube (n l : ℕ) (x : UnitTorus) (R : ℝ) : Window (n+1) where
  S i := if i.val ≤ l then ball x R else ∅
  measured i := by split <;> simp [measurableSet_ball]

theorem tube_open (n l : ℕ) (x : UnitTorus) (hR : 0 < R) : (tube n l x R).OpenSlot := by
  refine ⟨0,x,R,hR,?_⟩
  simp [tube]

def region (n l : ℕ) (x : UnitTorus) (hR : 0 < R) :=
  Window.includeNoise (tube_open n l x hR)

def test (n : ℕ) (x : UnitTorus) (s : ℝ) : Directions (n+1) :=
  oneSlot 0 (normalizedCell (ball x (s/2)) measurableSet_ball)

theorem normalized (x : UnitTorus) (hs : 0 < s) (hu : s ≤ 1) :
    ‖probeCell (ball x (s/2)) measurableSet_ball‖ = s^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [probeCell_sq,Seed.ball_small x (half_pos hs) (by linarith only [hu])]
  ring

theorem test_one (n : ℕ) (x : UnitTorus) (hs : 0 < s) :
    ‖test n x s‖ = 1 := by
  rw [test,oneSlot_norm]
  apply cell_one
  rw [Seed.ball_volume x (half_pos hs)]
  positivity

theorem test_value (n : ℕ) (x : UnitTorus) (hs : 0 < s) (hu : s ≤ 1) :
    coord (n+1) 0 (test n x s) =
      (s^2)⁻¹ • probeCell (ball x (s/2)) measurableSet_ball := by
  change coord (n+1) (0:Fin (n+1)).val (test n x s) = _
  rw [coord_apply,test,oneSlot_apply,if_pos rfl,normalizedCell,normalized x hs hu]

theorem test_later (n : ℕ) (x : UnitTorus) (s : ℝ) {j : ℕ} (hj : 0 < j) :
    coord (n+1) j (test n x s) = 0 := by
  unfold coord
  split
  · rename_i h
    change oneSlot 0 _ (⟨j,h⟩:Fin (n+1)) = _
    rw [oneSlot_apply,if_neg (fun e => hj.ne (congrArg Fin.val e))]
  · rfl

theorem region_support (n l : ℕ) (x : UnitTorus) (hR : 0 < R) (u : RealTorusL2) :
    Supported (region n l x hR u 0) (ball x R) := by
  have ht := (tube n l x R).mem.mp (Window.include_mem (tube_open n l x hR) u) 0
  simpa only [tube,Fin.val_zero,Nat.zero_le,if_true] using ht

theorem region_later (n l : ℕ) (x : UnitTorus) (hR : 0 < R) {j : ℕ} (hj : l < j)
    (u : RealTorusL2) : coord (n+1) j (region n l x hR u) = 0 := by
  by_cases hn : j < n+1
  · let i : Fin (n+1) := ⟨j,hn⟩
    change coord (n+1) i.val _ = _
    rw [coord_apply]
    have ht := (tube n l x R).mem.mp (Window.include_mem (tube_open n l x hR) u) i
    have hh : Supported (region n l x hR u i) ∅ := by
      simpa only [tube,if_neg (not_le.mpr hj),i] using ht
    apply Lp.ext
    filter_upwards [hh,Lp.coeFn_zero (μ:=(volume : Measure UnitTorus)) (E:=ℝ) (p:=2)] with z hz ht'
    exact (hz (by simp)).trans ht'.symm
  · rw [coord,dif_neg hn]
    rfl

theorem perpendicular (n l : ℕ) (hR : 0 < R) (hd : R+s/2 ≤ dist x y) (u : RealTorusL2) :
    ⟪region n l x hR u,test n y s⟫_ℝ = 0 := by
  have he : Disjoint (ball x R) (ball y (s/2)) := by
    refine disjoint_left.mpr fun z hz hy => ?_
    have h₁ := mem_ball.mp hz
    rw [dist_comm] at h₁
    linarith only [hd,h₁,mem_ball.mp hy,dist_triangle x z y]
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [test,oneSlot_apply]
  split
  · rename_i hi
    subst i
    exact separate (region_support n l x hR u)
      (cell_support _ measurableSet_ball (Subset.refl _)) he
  · exact inner_zero_right _

end Critical.Tangent.Cylindrical.Local

