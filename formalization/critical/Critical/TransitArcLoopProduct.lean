import Critical.TransitArcLoopMatrix
import Critical.TransitArcLoopPieces

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


variable {k l : I} {d b : ℂ} {N σ r : ℝ}
local notation "H" => Origin.root N
local notation "s" => radiusTime t

theorem base_price (hn : Wide N) (hs : 0 ≤ σ) (ht : s ≤ 1/(H)^100)
    (hp : ‖P μ a t V k - P μ a t V 0‖ ≤ s*(1210*meanSize (H)))
    (hd : ‖d‖ ≤ (H)^14*σ)
    (hc : damping (s) l * ‖C μ V l‖ ≤ 1/(H)^99)
    (hm : damping (s) l * ‖marked μ V 0 l‖ ≤ σ/(H)^39) :
    ‖baseForce μ a t V d k l‖ ≤ limitAt N (packet N σ) r t l/16 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have h₀ := pos t
  have h₁ := damping_pos (s) l
  refine limit_sixteenth (l:=l) (zero_lt_one.trans_le hn.1) hs
    (le_trans ?_ (base_budget hn.2.1 hs h₀.le ht))
  rw [baseForce,norm_mul,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num,mul_left_comm]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) ?_ (by positivity)
    (by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h₁.le).trans ?_
  rw [mul_add,norm_mul,norm_mul,mul_left_comm (damping (s) l) (‖factor a t‖ * ‖d‖)]
  exact add_le_add hm (mul_le_mul
    (mul_le_mul (factor_norm a t) hd (norm_nonneg _) (by positivity)) hc (by positivity)
    (by positivity))

theorem matrix_price (hn : Wide N) (hs : 0 ≤ σ) (ht : s ≤ 1/(H)^100) (hk : Low k)
    (hd : ‖d‖ ≤ (H)^14*σ) (hb : ‖b‖ ≤ σ/(H)^25)
    (hc : damping (s) l * ‖C μ V l‖ ≤ 1/(H)^99)
    (hm : s * ‖B μ V 0‖ ≤ tangentSize (H) σ) :
    ‖metricForce μ a t V d b k l‖ ≤ limitAt N (packet N σ) r t l/16 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have h₀ := pos t
  have h₁ := damping_pos (s) l
  refine limit_sixteenth (l:=l) (zero_lt_one.trans_le hn.1) hs
    (le_trans ?_ (metric_budget hn.2.1 hs h₀.le ht))
  rw [metricForce,norm_mul,mul_left_comm]
  refine mul_le_mul ((norm_add_le _ _).trans ?_) hc (by positivity) (by positivity)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num,Complex.norm_ofNat]
  refine add_le_add ?_ (mul_le_mul (mul_le_mul_of_nonneg_left (factor_norm _ _)
    zero_le_two) hb (norm_nonneg _) (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hk.coeff_move a t) (by norm_num))
    (norm_sub_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc (4:ℝ),mul_assoc _ (radiusTime t) (‖B μ V 0‖+‖d‖),
    mul_add (radiusTime t)]
  exact mul_le_mul_of_nonneg_left (add_le_add hm (mul_le_mul_of_nonneg_left hd h₀.le))
    (by positivity)

end Critical.Tangent.Cubic.Feed
