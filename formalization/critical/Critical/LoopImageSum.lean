import Critical.LoopImages

/-! No lattice error is charged at the central image. The same
summable majorant works for both convolution powers. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D
local notation "X" => Coordinates 4
variable {L t : ℝ} {x : X} {k : Grid 4}

def imageCost := 32 * ∑' k, envelope k

theorem image_nonneg : 0 ≤ imageCost :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => (Real.exp_pos _).le)

theorem period_sub (hL : 0 < L) (hx : ‖x‖ ≤ L/2) (ht : 0 < t)
    (hu : t ≤ L^2) :
    0 ≤ period L t x - euclidean t x ∧ period L t x - euclidean t x ≤ imageCost / L^2 := by
  classical
  have h₀ : HasSum (fun k : Grid 4 => if k = 0 then euclidean t x else 0)
      (euclidean t x) := hasSum_ite_eq _ _
  have hs := (periodic_sum hL ht x).sub h₀
  have hz : x + gridPoint L (0 : Grid 4) = x := by ext;simp [gridPoint]
  constructor
  · refine hasSum_le (fun k => ?_) hasSum_zero hs
    split
    · subst k
      simp [hz]
    rw [sub_zero]
    unfold euclidean
    positivity
  rw [imageCost,mul_div_right_comm]
  refine hasSum_le ?_ hs (envelope_sum.hasSum.mul_left (32/L^2))
  intro k
  split
  · subst k
    rw [hz,sub_self]
    unfold envelope
    positivity
  rename_i hk
  rw [sub_zero]
  exact translated hL hx ht hu hk

end Critical.TwoLoop.Return
