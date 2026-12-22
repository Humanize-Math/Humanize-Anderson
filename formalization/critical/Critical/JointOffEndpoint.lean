import Critical.JointOffIndep

/-! The two bounds on one diagonal test used in the small-ball
argument follow by taking a singleton rational combination. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

theorem single {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hp : Tendsto (fun n => 1/r n) atTop atTop)
    (f g : ℕ → Endpoint) (j : ℕ) :
    ∃ B C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ‖Endpoint.diagonal f g hr n j‖ ≤ B/(r n)^2 ∧
      energy (Endpoint.diagonal f g hr n j) ≤ C := by
  let T : Finset ℕ := {j}
  letI : Unique T := ⟨⟨⟨j,by simp [T]⟩⟩,fun i => Subtype.ext (Finset.mem_singleton.mp i.property)⟩
  let q := fun _ : T => (1:ℚ)
  obtain ⟨_,B,_,hB⟩ := Endpoint.control f g hr T q hp
  have he := Endpoint.norm_limit f g hr hp T q
  let C := ‖Endpoint.target (f j) (g j)‖^2 + 1
  have ht : Tendsto (fun n => energy (Endpoint.diagonal f g hr n j)) atTop
      (𝓝 (‖Endpoint.target (f j) (g j)‖^2)) := by
    simpa only [energy,Fintype.sum_unique,q,Rat.cast_one,one_smul] using he
  refine ⟨B,C,by unfold C; positivity,?_⟩
  filter_upwards [hB, ht.eventually (gt_mem_nhds (lt_add_one _))] with n hn hu
  refine ⟨?_,hu.le⟩
  have hd (x : UnitTorus) : Endpoint.diagonal f g hr n j x =
      Endpoint.tensor f g hr T q n (x,x) := by
    have hh := diagonalTensorTest_apply (fun i : T => (q i : ℝ))
      (fun i => (f i).window (hr n) n) (fun i => (g i).window (hr n) n) x
    simpa only [Endpoint.diagonal,Endpoint.tensor,diagonalTensorTest,Fintype.sum_unique,q,Rat.cast_one,one_smul] using hh
  refine (ContinuousMap.norm_le _ (le_trans (norm_nonneg _) hn.2.1)).mpr fun x => ?_
  rw [hd]
  exact ((Endpoint.tensor f g hr T q n).norm_coe_le_norm _).trans hn.2.1

end Critical.Shield.Alarm.OffBall


