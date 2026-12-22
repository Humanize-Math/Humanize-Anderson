import Critical.ClockWickCharge
import Critical.ClockWickMoving

/-! The margins of the stable ODE absorb the kinetic and scalar rates. -/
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




namespace WickPrefix
def threshold (N o t : ℝ) :=
  (tiny N^736 + Real.exp (-(t-o)))/1000000000000000000

theorem floor_bounds {c : ℝ} (hc : 1000000 ≤ c) (hn : N = c^16) :
    tiny N^736 = 1/c^23 ∧ tiny N^736 ≤ modeFloor N := by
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
  have h₀ : tiny N^736 = 1/c^23 := by
    rw [hn,tiny,← Real.rpow_natCast_mul hp.le,← Real.rpow_mul_natCast hp.le,
      one_div,← Real.rpow_natCast,← Real.rpow_neg hp.le]
    norm_num
  exact ⟨h₀,h₀.le.trans he⟩

theorem margin {C o ω l u t : ℝ} (hN : 0 < N) (hc : 1000000 ≤ N^(1/16:ℝ))
    (hC : 1 ≤ C) (hω : 0 < ω) (hu : ω ≤ 1) (hs : 1 ≤ C*ω)
    (hl : o ≤ l) (ht : o ≤ t) :
    2000000000000*threshold N o t ≤ pairPrice N C ω l u t ∧
    1000*threshold N o t ≤ thirdPrice N C ω l u t := by
  have hn : N = (N^(1/16:ℝ))^16 := by rw [← Real.rpow_mul_natCast hN.le]; norm_num
  obtain ⟨he,hf⟩ := floor_bounds hc hn
  have hh : Real.exp (-(t-o)) ≤ Real.exp (-ω*(t-l)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left hl hω.le])
  have ha := hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le hs)
  have hz : 0 ≤ tiny N^736 := pow_nonneg (tiny_pos hN).le _
  have hb := le_mul_of_one_le_left hz hC
  have hp := zero_lt_one.trans_le hC
  have hd : 0 ≤ C*ω*Real.exp (-ω*(u-t)) := by positivity
  unfold threshold pairPrice thirdPrice Stable.weight
  rw [← he]
  constructor
  · linarith only [ha,hb,hz,hd,Real.exp_pos (-(t-o))]
  · linarith only [ha,hb,hz,hd,Real.exp_pos (-(t-o)),mul_le_mul_of_nonneg_left hf hp.le]

theorem threshold_eventually {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, ∀ o t : ℝ,
      A*(N⁻¹*Real.exp (-(t-o))+tiny N^761) ≤ threshold N o t ∧
      2*tiny N^750 ≤ threshold N o t := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny_margins (1000000000000000000*A),
    tiny_margins 2000000000000000000] with N hN h₁ h₂
  intro o t
  have hz := tiny_pos (zero_lt_one.trans_le hN)
  have hs := tiny_small hN
  have ha := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hz.le hs (by decide : 737 ≤ 761)) hA
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hz.le hs (by decide : 1 ≤ 512)) hA
  rw [pow_one,tiny_512 (zero_lt_one.trans_le hN)] at hb
  have hc := pow_le_pow_of_le_one hz.le hs (by decide : 737 ≤ 750)
  unfold threshold
  have h₀ : A*N⁻¹ ≤ 1/1000000000000000000 := by linarith only [hb,h₁]
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_right h₁ (pow_nonneg hz.le 736),
      mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (-(t-o))).le,pow_nonneg hz.le 736]
  · linarith only [hc,mul_le_mul_of_nonneg_right h₂ (pow_nonneg hz.le 736),
      pow_nonneg hz.le 736,Real.exp_pos (-(t-o))]
end WickPrefix
end Critical.Shield.Method
