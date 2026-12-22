import Critical.TransitCloudProgram

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudEnvelopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

/-- All factors are measured in units X, a fixed power of the logarithmic
length. Both truncation losses can be smaller than any fixed exponential. -/
structure Envelope (m : Method q.setup) (A : ℝ) (d : ℕ) (K η C ε X : ℝ) : Prop where
  length : 1 ≤ A
  large : 8 ≤ X
  decay : Real.exp (-η*A) ≤ 1
  preimage : 0 ≤ C
  column : C/β ≤ X
  amount : C ≤ X
  drift : 128*K^2/β^2 ≤ X
  response : responseGain m ≤ X
  length_ratio : A^d ≤ X
  count : regularPrice q A d ≤ X
  tail : leak ⌊A⌋₊ ≤ Real.exp (-η*A)
  boundary : Real.sqrt (ε/(10*q.setup.δ)) ≤ Real.exp (-η*A)

private theorem suppress (q : Plan β) (n : ℕ) {M c η : ℝ}
    (_hM : 0 ≤ M) (hc : 0 < c) : ∀ᶠ A in atTop,
    Real.sqrt ((M*Real.exp (-c*aperture A n))/(10*q.setup.δ)) ≤ Real.exp (-η*A) := by
  let d := c/(2*((n:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_ge_atTop ((2*η+1)/d),
    eventually_ge_atTop (M/(10*q.setup.δ)),eventually_ge_atTop (0:ℝ)] with A hA hB ha
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hA) ha
  have hm : M/(10*q.setup.δ) ≤ Real.exp A := by linarith only [hB,Real.add_one_le_exp A]
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,pow_two,← Real.exp_add,Real.exp_le_exp,
    show -c*aperture A n = -d*A^2 by unfold d aperture; ring]
  linarith only [he]

theorem envelope (m : Method q.setup) (n d : ℕ) (K : ℝ) {C η M c : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hM : 0 ≤ M) (hc : 0 < c) :
    ∀ᶠ A in atTop, Envelope m A d K η C (M*Real.exp (-c*aperture A n)) (A^(d+2)) := by
  filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop (C/β),eventually_ge_atTop C,
    eventually_ge_atTop (128*K^2/β^2),eventually_ge_atTop (responseGain m),
    eventually_ge_atTop (2*q.setup.M*q.setup.loss.K),late_discount η,
    suppress (η := η) q n hM hc] with A ha hb h₁ h₂ h₃ h₄ ht he
  have h : 1 ≤ A := by linarith only [ha]
  have hp := zero_le_one.trans h
  have hs : A ≤ A^(d+2) := le_self_pow₀ h (by omega)
  refine ⟨h,ha.trans hs,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hη) hp),hC,hb.trans hs,h₁.trans hs,h₂.trans hs,h₃.trans hs,
    pow_le_pow_right₀ h (by omega),?_,?_,he⟩
  · exact (mul_le_mul_of_nonneg_right h₄ (pow_nonneg hp (d+1))).trans_eq
      (by rw [mul_comm,← pow_succ])
  · rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    exact ht.1.trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hp) (by norm_num)))

end Gauge
end Critical.Shield.Method.Vary
