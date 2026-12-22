import Critical.TransitArcScalarCap
import Critical.TransitArcScalarFirst

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 320000

variable {N W D C H A b v b₀ v₀ K δ d e : ℝ} {a L : Kinetic} {x y u w z : Fast}

open Tangent.Cubic.Feed.Scalar (Range)

def capacity (H : ℝ) := 4*H^3

theorem capacity_ge (hh : 1 ≤ H) : H ≤ capacity H := by
  unfold capacity
  linarith only [hh,le_self_pow₀ (n:=3) hh (by decide)]

structure Flight (N W H δ : ℝ) (a L : Kinetic) (z : Fast) (b v b₀ v₀ : ℝ) : Prop where
  start : Range H N (leading a) (leadingMark a L) b₀
  finish : Range H N (leading a) (leadingMark a L) b
  speed : leading a ≤ H
  top : N*b₀ ≤ H
  endTop : N*b ≤ H
  bounded : |scalarClock N a L b₀ v₀| ≤ 2
  initial : |scalarClock N a L b₀ v₀ * W - z.1| ≤ N^(-(2*δ))*W
  travel : |scalarClock N a L b v - scalarClock N a L b₀ v₀| ≤ N^(-(2*δ))/64
  matrix : z.2 = W • L

namespace Flight
variable (h : Flight N W H δ a L z b v b₀ v₀)
include h

theorem last (hn : 1 ≤ N) (hd : 0 ≤ δ) : |N*v| ≤ capacity H :=
  h.finish.capacity (zero_lt_one.trans_le hn) h.speed h.endTop
    (Tangent.Cubic.Feed.Scalar.end_size hn hd h.bounded h.travel)

theorem anchor (hn : 1 ≤ N) (hd : 0 ≤ δ) (hw : 0 ≤ W)
    (he : Close y u a L b v W N D (N^(-(2*δ))) (capacity H)) (hc : Control D C)
    (hk : capacity H ≤ K) (hp : C*(1+capacity H) ≤ K) :
    AtAnchor (N • tangent y u) z W K N (N^(-δ)) := by
  have hh := h.start.large
  have h₀ := capacity_ge hh
  have h₁ := h₀.trans hk
  have h₂ : N^(-(2*δ)) ≤ N^(-δ) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])
  have h₃ : N^(-(2*δ)) ≤ K*N^(-δ) :=
    h₂.trans (le_mul_of_one_le_left (by positivity) (hh.trans h₁))
  have hg : Range (capacity H) N (leading a) (leadingMark a L) b₀ :=
    ⟨hh.trans h₀,h.start.positive,h.start.inverse.trans h₀,h.start.slope.trans h₀,
      h.start.regular,h.start.floor.trans (mul_le_mul_of_nonneg_right h₀ (zero_le_one.trans hn))⟩
  have hu := zero_lt_one.trans_le hn
  have hv := h.start.velocity hu h.speed h.top (h.bounded.trans (by norm_num : (2:ℝ) ≤ 3))
  have h₄ : 4*H^2 ≤ capacity H :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide : 2 ≤ 3)) (by norm_num)
  refine step_anchor hg he hc hu hw h.finish.regular hk (h.speed.trans h₁)
    (hv.trans (mul_le_mul_of_nonneg_right (h₄.trans hk) h.start.regular.le))
    ?_ (h.travel.trans ((div_le_self (by positivity) (by norm_num)).trans h₃))
    (h.initial.trans (mul_le_mul_of_nonneg_right h₃ hw)) h.matrix
  exact mul_le_mul hp h₂ (by positivity) (zero_le_one.trans (hh.trans h₁))

end Flight
end Critical.LinearFlow.Meter
