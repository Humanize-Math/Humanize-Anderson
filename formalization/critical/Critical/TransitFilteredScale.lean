import Critical.TransitFiltered

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
variable {A M E n S C c : ℝ}

def ceiling (A : ℝ) := Real.exp (A/36)
def leakage (n : ℝ) := Real.exp (-(n^2)/6400)

theorem leakage_small {n : ℝ} : leakage n ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by norm_num))

theorem ceiling_large (h : 0 ≤ A) : 1 ≤ ceiling A :=
  Real.one_le_exp_iff.mpr (by positivity)

private theorem loss_price (hM : 1 ≤ M) :
    leakage n*(2*M+leakage n) + 4*Real.exp (-(n^2)/3200)*M*(M+leakage n) ≤
      11 * leakage n * M^2 := by
  have he : 0 ≤ leakage n := (Real.exp_pos _).le
  have hm := zero_le_one.trans hM
  have h₁ : leakage n ≤ M := leakage_small.trans hM
  have h₂ : Real.exp (-(n^2)/3200) ≤ leakage n :=
    Real.exp_le_exp.mpr (by linarith only [sq_nonneg n])
  have h₃ : M ≤ M^2 := by nlinarith only [hM]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (show 2*M+leakage n ≤ 3*M^2 by linarith only [h₁,h₃]) he)
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
        (by norm_num : (0:ℝ) ≤ 4)) hm)
        (show M+leakage n ≤ 2*M by linarith only [h₁]) (by positivity) (by positivity))).trans_eq ?_
  ring

theorem late_charge (C c : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ {n S : ℝ}, A-1 ≤ n → Real.exp (-A/44) ≤ S →
      ceiling A^2*(C*Real.exp (-6*A/25)/S^3) +
        (leakage n*(2*ceiling A+leakage n) +
          4*Real.exp (-(n^2)/3200)*ceiling A*(ceiling A+leakage n))*Real.exp (c*A) ≤
        Real.exp (-A/9)/2 := by
  filter_upwards [eventually_ge_atTop (max 44 (max (1000*C) (6400*(c+2)+2)))]
    with A ha n S hn hS
  obtain ⟨hl,hc,hd⟩ := show 44 ≤ A ∧ 1000*C ≤ A ∧ 6400*(c+2)+2 ≤ A by
    simpa only [max_le_iff] using ha
  have hp : 0 < A := by linarith only [hl]
  have hs := (Real.exp_pos _).trans_le hS
  have h₁ : ceiling A^2*(C*Real.exp (-6*A/25)/S^3) ≤ Real.exp (-A/9)/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hx : 4*C ≤ Real.exp (A/250) := by
      linarith only [hc,Real.add_one_le_exp (A/250)]
    rw [show ceiling A^2*(C*Real.exp (-6*A/25))*4 =
      (4*C)*(ceiling A^2*Real.exp (-6*A/25)) by ring]
    refine (mul_le_mul_of_nonneg_right hx (by unfold ceiling; positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hS 3) (Real.exp_pos _).le)
    unfold ceiling
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,
      Real.exp_le_exp]
    push_cast
    linarith only [hp]
  have h₂ : 11*leakage n*ceiling A^2*Real.exp (c*A) ≤ Real.exp (-A/9)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),show 11*leakage n*ceiling A^2*Real.exp (c*A)*4 =
      44*(leakage n*ceiling A^2*Real.exp (c*A)) by ring]
    unfold ceiling leakage
    refine (mul_le_mul_of_nonneg_right (show 44 ≤ Real.exp A by
      linarith only [hl,Real.add_one_le_exp A]) (by positivity)).trans ?_
    rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    push_cast
    have hu := pow_le_pow_left₀ (show 0 ≤ A-1 by linarith only [hl]) hn 2
    linarith only [hu,hp,mul_le_mul_of_nonneg_right hd hp.le]
  refine (add_le_add h₁ ((mul_le_mul_of_nonneg_right
    (loss_price (n:=n) (ceiling_large hp.le)) (Real.exp_pos _).le).trans h₂)).trans_eq ?_
  ring

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
