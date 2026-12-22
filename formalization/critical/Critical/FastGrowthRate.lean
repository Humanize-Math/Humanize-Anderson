import Critical.FastThetaBill

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastGrowthRateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e h R g y' z : ℝ}

def shape (K : ℝ) := 2*K^2+2*K
def speed (K : ℝ) := 2*K^2+K^3
def error (K : ℝ) := (2*K+12)*(K*K)^2 + 8*K*K^2*(K*K)
def rise (A K : ℝ) := speed K + shape K*units A
def rest (A K : ℝ) := shape K*units A + error K

theorem rise_nonneg (hA : Near A) (hk : 0 ≤ K) : 0 ≤ rise A K := by
  have := hA.units_nonneg
  unfold rise speed shape
  positivity

theorem rest_nonneg (hA : Near A) (hk : 0 ≤ K) : 0 ≤ rest A K := by
  have := hA.units_nonneg
  unfold rest error shape
  positivity

structure Row (K q b d e h : ℝ) : Prop where
  pos : 0 < q
  rate : 0 < d
  large : 1 ≤ K
  clock : d ≤ K
  direction : |e| ≤ K
  lower : 0 < b
  upper : b ≤ K*q
  time : 0 ≤ h
  short : h ≤ 1

namespace Row
variable (r : Row K q b d e h)
include r

theorem charge (hL : ‖L‖ ≤ 1) (v : ℝ) :
    b^2 + |2*b*v| + b^2*‖L‖ ≤ shape K*q*(q+|v|) := by
  have hp := r.pos
  have hk := zero_lt_one.trans_le r.large
  have hb := r.lower
  have hh := pow_le_pow_left₀ hb.le r.upper 2
  have hu := mul_le_of_le_one_right (sq_nonneg b) hL
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*b)]
  unfold shape
  linarith only [hh,hu,mul_le_mul_of_nonneg_right r.upper (abs_nonneg v),
    show 0 ≤ K^2*q*|v| by positivity,show 0 ≤ K*q^2 by positivity]

theorem drift (v : ℝ) :
    |(2*d*b*v+e*b^2)*h| ≤ speed K*q*(q+|v|)*h := by
  have hp := r.pos
  have hk := zero_lt_one.trans_le r.large
  have hb := r.lower
  have hd := r.rate
  have hm := mul_le_mul r.clock r.upper hb.le hk.le
  have he := mul_le_mul r.direction (pow_le_pow_left₀ hb.le r.upper 2) (sq_nonneg _) hk.le
  rw [abs_mul,abs_of_nonneg r.time]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) r.time
  rw [abs_mul,abs_mul e,abs_of_pos (by positivity : 0 < 2*d*b),
    abs_of_nonneg (sq_nonneg b)]
  unfold speed
  linarith only [he,mul_le_mul_of_nonneg_right hm (abs_nonneg v),
    show 0 ≤ K^3*q*|v| by positivity,show 0 ≤ K^2*q^2 by positivity]

theorem euler (v : ℝ) :
    localError d e b v h ≤ error K*q*q*(q+|v|)*h := by
  have hp := r.pos
  have hk := zero_lt_one.trans_le r.large
  have hb := r.lower
  have hd := r.rate
  have ht := r.time
  have hm := mul_le_mul r.clock r.upper hb.le hk.le
  have hh : d*b*h ≤ K*(K*q)*h := mul_le_mul_of_nonneg_right hm ht
  have h₁ : (d*b*h)^2 ≤ (K*(K*q))^2*h := by
    refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht r.short (by decide)) (sq_nonneg _)
  have h₂ : |e*b^2*h| ≤ K*(K*q)^2 := by
    rw [abs_mul,abs_of_nonneg ht,abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact (mul_le_of_le_one_right (by positivity) r.short).trans
      (mul_le_mul r.direction (pow_le_pow_left₀ hb.le r.upper 2) (sq_nonneg _) hk.le)
  have h₃ : 2*b+12*|v| ≤ (2*K+12)*(q+|v|) := by
    linarith only [r.upper,hp,show 0 ≤ K*|v| by positivity]
  unfold localError error
  refine (add_le_add (mul_le_mul h₃ h₁ (sq_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤8)) hh
      (by positivity) (by positivity))).trans ?_
  have h₄ : 0 ≤ 8*K*K^2*(K*K)*q*q*|v| *h := by positivity
  linarith only [h₄]

end Row
end Growth
end Critical.LinearFlow.Meter.Trace
