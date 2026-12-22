import Critical.TransitArcTurnPrice
import Critical.TransitArcTurnCost
import Critical.TransitArcLoopPieces
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 415000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
variable {D g H : ℝ}
local notation "s" => radiusTime t

variable {N σ r y : ℝ}
local notation "R" => Origin.root N


open LinearFlow.Meter Origin
variable {U : Channels Ω} {J K : Coordinates.Kinetic} {k l : I}

theorem Low.change (h : Low k) (J K : Coordinates.Kinetic) :
    ‖(metricSymbol K k : ℂ) - (metricSymbol J k : ℂ)‖ ≤ 512*‖K-J‖ := by
  let G (L : Coordinates.Kinetic) : KineticMatrix :=
    Matrix.of fun i j => L (Trajectory.Body.index i j)
  have he : ∀ i j, |G K i j - G J i j| ≤ ‖K-J‖ := by
    intro i j
    simpa only [G,Matrix.of_apply,Pi.sub_apply,Real.norm_eq_abs] using
      norm_le_pi_norm (K-J) (Trajectory.Body.index i j)
  have hv := matrixForm_change (norm_nonneg (K-J)) he (periodicFrequency 1 k)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine hv.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (show squareSum _ ≤ 128 from h) (norm_nonneg (K-J))]

theorem turn_pair (hn : Wide N) (hs : 0 < σ) (hk : Low k)
    (hx : Warm.Turns μ U V (s) (1/N^9) σ)
    (hd : ‖(metricSymbol J k : ℂ)‖ ≤ (R)^14*σ)
    (hc : damping (s) l * ‖C μ V l‖ ≤ 1/(R)^99) (a : RealAxis.HeatSymbol) (K : Coordinates.Kinetic) :
    ‖contrast μ a t V (metricSymbol K k) k l - contrast μ a t U (metricSymbol J k) k l‖ /
      limitAt N (packet N σ) r t l ≤ 1/N^2 + (R)^6/σ*‖K-J‖ := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < R := by linarith only [hn.2.1]
  have h₀ := pos t
  have h₁ := damping_pos (s) l
  let d : ℂ := metricSymbol J k
  let e : ℂ := metricSymbol K k
  have he : contrast μ a t V e k l - contrast μ a t U d k l =
      Warm.angular (fun i => marked μ V i l - marked μ U i l) k +
      (2*factor a t*d*(C μ V l-C μ U l) + 2*factor a t*(e-d)*C μ V l) := by
    unfold contrast gap Warm.angular marked
    ring
  rw [he,div_le_iff₀ (limitAt_pos hp (by unfold packet;positivity) _ _ _),
    mul_comm _ (limitAt _ _ _ _ _),limitAt,div_mul_eq_mul_div,le_div_iff₀ h₁,mul_comm _ (damping _ _)]
  have hw := mul_le_mul (packet_lower hp hs.le r t) (warm_small h₀.le l)
    h₀.le (by unfold pairSize packet;positivity)
  have hb := scalar_turn hn.2.1 hs h₀ (norm_nonneg (K-J))
  rw [hundred hp] at hb
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right hw (by positivity)))
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) h₁.le).trans ?_
  rw [mul_add]
  refine add_le_add (hx.angle k hk l)
    ((mul_le_mul_of_nonneg_left (norm_add_le _ _) h₁.le).trans ?_)
  rw [mul_add]
  have hf : ‖2*factor a t‖ ≤ 2*(2*s) := by
    rw [norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (factor_norm a t) zero_le_two
  refine add_le_add ?_ ?_
  · rw [norm_mul,norm_mul,mul_left_comm]
    exact mul_le_mul (mul_le_mul hf hd (norm_nonneg _) (by positivity)) (hx.core l)
      (by positivity) (by positivity)
  rw [norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul (mul_le_mul hf (hk.change J K) (norm_nonneg _) (by positivity)) hc
    (by positivity) (by positivity)

theorem turn_third (hn : Wide N) (hs : 0 < σ)
    (hx : Warm.Turns μ U V (s) (1/N^9) σ) (k l j : I) (r : ℝ) :
    ‖variation μ V k l j - variation μ U k l j‖ / thirdLimit N σ r t k l j ≤ 1/N^2 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ R := by linarith only [hn.2.1]
  have hr := zero_lt_one.trans_le hh
  have h₀ := pos t
  rw [div_le_iff₀ ((thirdLimit_rising hp hs r k l j).pos t),
    thirdLimit,← mul_div_assoc,le_div_iff₀ (veil_pos _ _ _ _),mul_comm _ (veil _ _ _ _)]
  refine (hx.triple k l j).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left
    (show σ/(R)^136 ≤ thirdCost N σ r t from le_add_of_nonneg_right (by positivity))
    (by positivity))) h₀.le
  refine le_trans (b:=1/N^2*(σ/N^7)) ?_ ?_
  · exact le_of_eq (by ring)
  have hx : (R)^136 ≤ N^7 := by
    refine le_trans (pow_le_pow_right₀ hh (by decide : 136 ≤ 100*7)) ?_
    rw [pow_mul,hundred hp]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs.le (by positivity) hx) (by positivity)

end Critical.Tangent.Cubic.Feed
