import Critical.ClockTreePhysical

/-! The initial layer fits inside the left boundary term of the stable profile. -/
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

namespace Angular
open Alarm.Mass.Force.Mean PairPath

open Tree



local notation "Θ" => TwoLoop.Physical.Character.allowance

theorem slot {M p C A : ℝ} (hm : 1 ≤ M) (hp : 1/2/M ≤ p)
    (hc : 0 ≤ C) (hε : 10000000000000*Θ*C*tiny M ≤ 1/2)
    {n k : ℕ} (hn : 1+512+k ≤ n) (ha : tiny M^k ≤ A) :
    C*tiny M^n * (10000000*Θ) ≤ A*p/51200 := by
  have ht : 0 < Θ := by linarith only [allowance_lo]
  have hm' := zero_lt_one.trans_le hm
  have hu := tiny_pos hm'
  have hu' : tiny M^512 ≤ 2*p := by
    rw [tiny_512 hm']; rw [div_eq_mul_inv (1/2:ℝ)] at hp; linarith only [hp]
  have h₀ : tiny M^n ≤ tiny M*(tiny M^512*tiny M^k) := by
    simpa only [pow_add,pow_one,mul_assoc] using pow_le_pow_of_le_one hu.le (tiny_small hm) hn
  have hp' := (show 0 ≤ 1/2/M by positivity).trans hp
  have h₁ := mul_le_mul hu' ha (pow_nonneg hu.le k) (show 0 ≤ 2*p by positivity)
  have h₂ := mul_le_mul hε h₁ (by positivity) (show (0:ℝ) ≤ 1/2 by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hc) (by positivity)).trans ?_
  have hA := (pow_nonneg hu.le k).trans ha
  linarith only [h₂,mul_nonneg hA hp']

theorem fits {M C D p ω H o l u : ℝ}
    (hn : 1 ≤ N) (hm : N ≤ M) (hc : 1000000 ≤ N^(1/16:ℝ))
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h₁ : 10000000000000*Θ*C*tiny M ≤ 1/2)
    (h₂ : 10000000000000*Θ*D*tiny M ≤ 1/2)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hH : 1 ≤ H) (hH' : 1 ≤ H*ω)
    (ho : o ≤ t) (hl : o ≤ l) (hp : 1/2/M ≤ p) :
    (C*tiny M^1261+D*tiny M^1004*Real.exp (-(t-o)))*(radiusTime t)^2 ≤
      pairPrice N H ω l u t*p*(radiusTime t)^2/(10000000*Θ) := by
  have ht : 0 < Θ := by linarith only [allowance_lo]
  have hn' := zero_lt_one.trans_le hn
  have hm' := hn'.trans_le hm
  have hu := tiny_pos hm'
  obtain ⟨he,_⟩ := floor_bounds hc (show N = (N^(1/16:ℝ))^16 by
    rw [← Real.rpow_mul_natCast hn'.le]; norm_num)
  have ha : tiny M^736 ≤ H*tiny N^736 := (pow_le_pow_left₀ hu.le (Real.rpow_le_rpow_of_nonpos hn' hm
    (by norm_num : (-1/512:ℝ) ≤ 0)) 736).trans (le_mul_of_one_le_left
      (pow_nonneg (tiny_pos hn').le 736) hH)
  have h₀ := slot (hn.trans hm) hp hC h₁ (by decide : 1+512+736 ≤ 1261) ha
  have h₃ := slot (hn.trans hm) hp hD h₂ (by decide : 1+512+0 ≤ 1004)
    (show tiny M^0 ≤ 1 from (pow_zero _).le)
  have hp' := (show 0 ≤ 1/2/M by positivity).trans hp
  have hb : Real.exp (-(t-o)) ≤ H*ω*Real.exp (-ω*(t-l)) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le hH')
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr ho) hω',
      mul_le_mul_of_nonneg_left (sub_le_sub_left hl t) hω.le]
  have h₄ := mul_le_mul h₃ hb (Real.exp_pos _).le (by positivity)
  rw [← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ?_) (sq_nonneg _)
  unfold pairPrice Stable.weight
  rw [← he]
  have hH₀ := zero_le_one.trans hH
  linarith only [h₀,h₄,show 0 ≤ H*ω*Real.exp (-ω*(u-t))*p by positivity]

end Angular
end Critical.Shield.Method

