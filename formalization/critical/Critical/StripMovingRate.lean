import Critical.StripSteady

/-! A bound on the derivative of a moving measurement can be
integrated on the same intervals as a fixed measurement. -/
noncomputable section
namespace Critical.Trajectory.Chart.Partition
open StripChain
set_option maxHeartbeats 260000
variable {N K δ c x y d : ℝ} {p : Partition K N δ c}

def movingRate (K N δ c d : ℝ) :=
  fieldCost K N c + sensitivity K N δ d * moveCost K N δ

theorem travel_track {z : ℕ → ℝ} (hx : z 0 = x) (hy : z p.n = y)
    (hV : 0 ≤ fieldCost K N c) (hH : 0 ≤ sensitivity K N δ d)
    (h : ∀ i < p.n, |z (i+1)-z i| ≤ fieldCost K N c + p.θ i * movingRate K N δ c d) :
    p.travel.Track x y d := by
  let V := fieldCost K N c
  let H := sensitivity K N δ d
  let R := moveCost K N δ
  have hc (i) (hi : i < p.n) :
      ∃ w u, |w-z i| ≤ p.θ i * V ∧ |u-w| ≤ V ∧
        |z (i+1)-u| ≤ H*‖p.distanceAt (i+1)-p.distanceAt i‖ := by
    have hr : 0 ≤ p.θ i*R := (norm_nonneg _).trans (p.shift i hi)
    have ht := mul_nonneg (p.nonneg i hi) hV
    have hu := mul_nonneg hH hr
    have he := h i hi
    rw [movingRate,mul_add,mul_left_comm (p.θ i) (sensitivity K N δ d)] at he
    obtain ⟨u,h₁,h₂⟩ := split_distance (add_nonneg hV ht) hu
      (show |z (i+1)-z i| ≤ V+p.θ i*V+H*(p.θ i*R) from he.trans_eq (add_assoc _ _ _).symm)
    obtain ⟨w,h₃,h₄⟩ := split_distance ht hV (h₁.trans_eq (add_comm _ _))
    exact ⟨w,u,h₃,h₄,by rw [p.distance_step hi]; exact h₂⟩
  choose! w u hh using hc
  exact of_changes (p:=p.travel) (w:=w) (u:=u) hx hy
    (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2.1) (fun i hi => (hh i hi).2.2)

end Critical.Trajectory.Chart.Partition
