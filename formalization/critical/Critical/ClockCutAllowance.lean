import Critical.ClockCutActual

/-! Absorption of the initial strip and the summed switches into the clock tolerance. -/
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



theorem floor_packet {c : ℝ} (hc : 1000000 ≤ c) (hn : N = c^16) :
    tiny N^704 ≤ modeFloor N := by
  have hc' : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le hc'
  have he : 1/c^22 ≤ modeFloor N := by
    have hh : 1/c^17 ≤ 1/(8*N) := by
      rw [hn]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show c^17 = c*c^16 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 5/4))
    rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hc' (by norm_num)
  have h₀ : tiny N^704 = 1/c^22 := by
    rw [hn,tiny,← Real.rpow_natCast_mul hp.le,← Real.rpow_mul_natCast hp.le,
      one_div,← Real.rpow_natCast,← Real.rpow_neg hp.le]
    norm_num
  exact h₀.le.trans he

theorem packet_slot {n k : ℕ} {M p C A : ℝ} (hm : 1 ≤ M) (hp : 1/2/M ≤ p)
    (hc : 0 ≤ C) (hε : 1000000000*C*tiny M ≤ 1/2)
    (hn : 1+1024+k ≤ n) (ha : tiny M^k ≤ A) :
    1000000000*(C*tiny M^n) ≤ 2*p^2*A := by
  have hm' := zero_lt_one.trans_le hm
  have hu := tiny_pos hm'
  have hu' : tiny M^512 ≤ 2*p := by
    rw [tiny_512 hm'];rw [div_eq_mul_inv (1/2:ℝ)] at hp;linarith only [hp]
  have h₀ : tiny M^n ≤ tiny M*((tiny M^512)^2*tiny M^k) := by
    rw [← pow_mul,← pow_add,← pow_succ']
    exact pow_le_pow_of_le_one hu.le (tiny_small hm) (by omega)
  have h₁ := mul_le_mul (pow_le_pow_left₀ (pow_nonneg hu.le _) hu' 2) ha
    (pow_nonneg hu.le k) (sq_nonneg _)
  have h₂ := mul_le_mul hε h₁ (mul_nonneg (sq_nonneg _) (pow_nonneg hu.le _))
    (show (0:ℝ) ≤ 1/2 by norm_num)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₀ hc]

theorem packet_fit {M C D p ω H o l u : ℝ}
    (hn : 1 ≤ N) (hm : N ≤ M) (hc : 1000000 ≤ N^(1/16:ℝ))
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h₁ : 1000000000*C*tiny M ≤ 1/2)
    (h₂ : 1000000000*D*tiny M ≤ 1/2)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hH : 1 ≤ H) (hH' : 1 ≤ H*ω)
    (ho : o ≤ t) (hl : o ≤ l) (hp : 1/2/M ≤ p) :
    FourPoint.envelope (C*tiny M^1755) (D*tiny M^1262) o t ≤
      thirdPrice N H ω l u t*(radiusTime t)^2*p^2/100000 := by
  have hn' := zero_lt_one.trans_le hn
  have hm' := hn'.trans_le hm
  have hu := tiny_pos hm'
  have he := floor_packet hc (show N = (N^(1/16:ℝ))^16 by
    rw [← Real.rpow_mul_natCast hn'.le]; norm_num)
  have ha : tiny M^704 ≤ H*modeFloor N := (pow_le_pow_left₀ hu.le (Real.rpow_le_rpow_of_nonpos hn' hm
    (by norm_num : (-1/512:ℝ) ≤ 0)) 704).trans (he.trans (le_mul_of_one_le_left
      ((pow_nonneg (tiny_pos hn').le 704).trans he) hH))
  have h₀ := packet_slot (hn.trans hm) hp hC h₁ (by decide : 1+1024+704 ≤ 1755) ha
  have h₃ := packet_slot (hn.trans hm) hp hD h₂ (by decide : 1+1024+0 ≤ 1262)
    (show tiny M^0 ≤ 1 from (pow_zero _).le)
  have hb : Real.exp (-(t-o)) ≤ H*ω*Real.exp (-ω*(t-l)) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le hH')
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr ho) hω',
      mul_le_mul_of_nonneg_left (sub_le_sub_left hl t) hω.le]
  have h₄ := mul_le_mul h₃ hb (Real.exp_pos _).le (by positivity)
  rw [mul_right_comm _ _ (p^2),← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold thirdPrice Stable.weight
  have hH₀ := zero_le_one.trans hH
  linarith only [h₀,h₄,show 0 ≤ H*ω*Real.exp (-ω*(u-t))*p^2 by positivity,
    mul_nonneg (show 0 ≤ C by exact hC) (pow_nonneg hu.le 1755),
    mul_nonneg (mul_nonneg hD (pow_nonneg hu.le 1262)) (Real.exp_pos (-(t-o))).le]

theorem packet_switch {K n C : ℝ} (hN : 1 ≤ N) (hn : n ≤ K*N) (hk : 0 ≤ K) :
    C*tiny N^1755+n*(651*tiny N^2500) ≤ (C+651*K)*tiny N^1755 := by
  have hp := zero_lt_one.trans_le hN
  have hu := tiny_pos hp
  have hh : N*tiny N^2500 ≤ tiny N^1755 := by
    rw [show (2500:ℕ) = 512+1988 from rfl,pow_add,← mul_assoc,tiny_512 hp,
      mul_inv_cancel₀ hp.ne',one_mul]
    exact pow_le_pow_of_le_one hu.le (tiny_small hN) (by decide)
  linarith only [mul_le_mul_of_nonneg_left hh hk,mul_le_mul_of_nonneg_right hn (pow_nonneg hu.le 2500)]

end Angular
end Critical.Shield.Method

