import Critical.ClockBinaryJump

/-! A common linear stability budget for the two Wick pair equations. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix


namespace WickPrefix

theorem pair_margin {M o C ω l u : ℝ} (hN : 0 < N) (hm : N ≤ M) (hc : 1000000 ≤ N^(1/16:ℝ))
    (hC : 1 ≤ C) (hω : 0 < ω) (hu : ω ≤ 1) (hs : 1 ≤ C*ω)
    (hl : o ≤ l) (ht : o ≤ t) (h₁ : t ≤ u) :
    22000*Quartic.reserve M o u t ≤ thirdPrice N C ω l u t/6400 ∧
    21*threshold N o t ≤ thirdPrice N C ω l u t/6400 ∧
    pairPrice N C ω l u t/200 ≤ thirdPrice N C ω l u t/6400 := by
  have hn : N = (N^(1/16:ℝ))^16 := by rw [← Real.rpow_mul_natCast hN.le]; norm_num
  have hh : Real.exp (-(t-o)) ≤ Real.exp (-ω*(t-l)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left hl hω.le])
  have hx : Real.exp (-(u-t)) ≤ Real.exp (-ω*(u-t)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h₁)])
  have h₀ := hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le hs)
  have h₂ := hx.trans (le_mul_of_one_le_left (Real.exp_pos _).le hs)
  have htiny : tiny M^736 ≤ tiny N^736 := pow_le_pow_left₀ (tiny_pos (hN.trans_le hm)).le
    (Real.rpow_le_rpow_of_nonpos hN hm (by norm_num)) _
  have hz : 0 ≤ tiny M^736 := pow_nonneg (tiny_pos (hN.trans_le hm)).le _
  have hb := htiny.trans (le_mul_of_one_le_left (hz.trans htiny) hC)
  have hw := (floor_bounds hc hn).2
  have hh₁ := mul_le_mul_of_nonneg_left hw (zero_le_one.trans hC)
  have hh₂ : 0 ≤ C*ω*Real.exp (-ω*(u-t)) := by positivity
  have hh₃ : 0 ≤ C*ω*Real.exp (-ω*(t-l)) := by positivity
  have hh₄ := le_mul_of_one_le_left (pow_nonneg (tiny_pos hN).le 736) hC
  unfold Quartic.reserve threshold pairPrice thirdPrice Stable.weight
  rw [← (WickPrefix.floor_bounds hc hn).1]
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₀,h₂,hb,hz,Real.exp_pos (-(t-o)),Real.exp_pos (-(u-t)),
    hh₁,hh₂,hh₃,hh₄,pow_nonneg (tiny_pos hN).le 736]

theorem pair_count {k C c : ℝ} (hc : 1000000 ≤ c) (hn : N = c^16)
    (hC : 256 ≤ C) (hk : k ≤ c^18) :
    k * modeFee N ≤ C/256000/2*modeFloor N := by
  have hc' : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le hc'
  have he : 1/c^23 ≤ modeFloor N := by
    have hh : 1/c^18 ≤ 1/(8*N) := by
      rw [hn]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show c^18 = c^2*c^16 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hc]) (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 5/4))
    rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hc' (by norm_num)
  have hh : k*modeFee N ≤ C/256000/2*(1/c^23) := by
    unfold modeFee
    rw [hn]
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
    have ht : 2000 ≤ c^23 :=
      (show 2000 ≤ c by linarith only [hc]).trans (le_self_pow₀ hc' (by decide))
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 ≤ c^41 by positivity, mul_le_mul_of_nonneg_right ht (show 0 ≤ c^41 by positivity),
      mul_le_mul_of_nonneg_right hC (show 0 ≤ c^64 by positivity)]
  exact hh.trans (mul_le_mul_of_nonneg_left he (by positivity))


end WickPrefix
end Critical.Shield.Method
