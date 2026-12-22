import Critical.ClockBinaryPrice

/-! Absorption of the squared covariance errors after the initial logarithmic interval. -/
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


theorem squared_cost {A : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {M C ω l u t o p F : ℝ}, N ≤ M →
      1 ≤ C → 0 < ω → ω ≤ 1 → 1 ≤ C*ω → 2*δ*Real.log N ≤ ω*(l-o) → o ≤ t →
      (1/2)/M ≤ p → 0 ≤ F → F ≤ A/M*(tiny M^505+Real.exp (-(t-o))) →
      radiusTime t*2 ≤ M⁻¹^4 →
      radiusTime t ≤ thirdPrice N C ω l u t/256 ∧ (F/p)^2 ≤ thirdPrice N C ω l u t/256 := by
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),hc,tiny_margins 1000000,
    tiny_margins (8000000*A^2),(tendsto_rpow_atTop hδ).eventually
      (eventually_ge_atTop (8000000*A^2))] with N hN hc h₁ h₂ h₃
  intro M C ω l u t o p F hM hC hω hw h₀ hl ht hp hF hA' hτ
  have hn := zero_lt_one.trans_le hN
  have hm := hn.trans_le hM
  have hz := tiny_pos hn
  have hsmall := tiny_small hN
  have he := (floor_bounds hc (show N = (N^(1/16:ℝ))^16 by
    rw [← Real.rpow_mul_natCast hn.le]; norm_num)).2
  have hv := he.trans (le_mul_of_one_le_left ((pow_nonneg hz.le _).trans he) hC)
  have he₁ : 0 ≤ C*ω*Real.exp (-ω*(u-t)) := by positivity
  have he₂ : 0 ≤ C*ω*Real.exp (-ω*(t-l)) := by positivity
  have hτ' : M⁻¹^4 ≤ tiny N^737 := by
    refine (pow_le_pow_left₀ (by positivity) (inv_anti₀ hn hM) 4).trans ?_
    rw [← tiny_512 hn,← pow_mul]
    exact pow_le_pow_of_le_one hz.le hsmall (by decide)
  constructor
  · unfold thirdPrice Stable.weight
    linarith only [hτ,hτ',hv,he₁,he₂,mul_le_mul_of_nonneg_right h₁ (pow_nonneg hz.le 736),
      pow_nonneg hz.le 736]
  have hM' : tiny M^505 ≤ tiny N^505 := pow_le_pow_left₀ (tiny_pos hm).le
    (Real.rpow_le_rpow_of_nonpos hn hM (by norm_num)) _
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hu : F/p ≤ 2*A*(tiny N^505+Real.exp (-(t-o))) := by
    rw [div_le_iff₀ hp']
    refine hA'.trans ((mul_le_mul_of_nonneg_left (add_le_add hM' le_rfl) (by positivity : 0 ≤ A/M)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
    exact le_of_eq (by ring)
  have h₄ : 8000000*A^2*Real.exp (-(t-o))^2 ≤ C*ω*Real.exp (-ω*(t-l)) := by
    refine (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans
      (le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le h₀))
    rw [Real.rpow_def_of_pos hn,← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [hl,ht,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr ht),
      mul_nonneg hδ.le (Real.log_nonneg hN)]
  have h₅ : 8000000*A^2*(tiny N^505)^2 ≤ C*modeFloor N := by
    rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hsmall
      (by decide : 737 ≤ 505*2)) (by positivity : 0 ≤ 8000000*A^2)).trans (le_trans ?_ hv)
    linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hz.le 736),pow_nonneg hz.le 736]
  have h₆ := mul_le_mul_of_nonneg_left (sq_nonneg (tiny N^505 - Real.exp (-(t-o)))) (sq_nonneg A)
  refine (pow_le_pow_left₀ (div_nonneg hF hp'.le) hu 2).trans ?_
  unfold thirdPrice Stable.weight
  linarith only [h₄,h₅,h₆,he₁,he₂,hv,pow_nonneg hz.le 736]

end WickPrefix
end Critical.Shield.Method
