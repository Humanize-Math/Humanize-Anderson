import Critical.TransitCloudFactors
import Critical.TransitCloudRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudPolynomialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Envelope
variable {d : ℕ} {η C ε X H T Z : ℝ} (h : Envelope m A d K η C ε X)

include h

theorem basic (hH : 0 ≤ H) (hT : 0 ≤ T) (hZ : 0 ≤ Z) :
    basicCost q A d C ε H T (2*Z) ≤ X^7*(H+Real.exp (-η*A)*(T+Z)) := by
  let L := regularSize q A d C
  let E := regularError q A d C ε
  let e := Real.exp (-η*A)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hx : 1 ≤ X := by linarith only [h.large]
  obtain ⟨hl,hu⟩ := h.size
  obtain ⟨hr,ht⟩ := h.residue
  have hp : L^2 ≤ X^7 :=
    (pow_le_pow_left₀ hl hu 2).trans ((le_of_eq (show (X^3)^2 = X^6 by ring)).trans
      (pow_le_pow_right₀ hx (by decide)))
  have hb : E ≤ X^3 := ht.trans (mul_le_of_le_one_right (by positivity) h.decay)
  have hm : 2*L + E ≤ 3*X^3 := by
    change L ≤ X^3 at hu
    linarith only [hu,hb]
  have hw : 3*X^6 ≤ X^7 :=
    (mul_le_mul_of_nonneg_right (show 3 ≤ X by linarith only [h.large])
      (by positivity : 0 ≤ X^6)).trans_eq (by ring)
  have ht' : E*(2*L+E) ≤ X^7*e := by
    refine (mul_le_mul ht hm (add_nonneg (mul_nonneg (by norm_num) hl) hr) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hw he)
  have hc : C/β*((2*Z)*Real.sqrt (ε/(10*q.setup.δ))) ≤ X^7*(e*Z) := by
    refine (mul_le_mul h.column (mul_le_mul_of_nonneg_left h.boundary (by positivity))
      (by positivity) (by positivity)).trans ?_
    have h₁ : 2*X ≤ X^7 := (mul_le_mul_of_nonneg_right
      (show 2 ≤ X^6 by
        have h₂ : X ≤ X^6 := le_self_pow₀ hx (by decide)
        linarith only [h₂,h.large]) (by positivity : 0 ≤ X)).trans_eq (by ring)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₁ (by positivity :
      0 ≤ e*Z))
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp hH)
    (mul_le_mul_of_nonneg_left ht' hT)) hc).trans_eq (by unfold e; ring)

theorem compression (v : Input) (hZ : 0 ≤ Z) :
    compressionCost K β A η Z v ≤ X^7*(‖kinetic v.2.1‖+Real.exp (-η*A)*Z) := by
  have hx : 1 ≤ X := by linarith only [h.large]
  have h₁ : 1+X ≤ X^7 := by
    refine le_trans ?_ (pow_le_pow_right₀ hx (by decide : 2 ≤ 7))
    nlinarith only [h.large,sq_nonneg (X-2)]
  have hh := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (kinetic v.2.1))
  have hc : 128*‖kinetic v.2.1‖*K^2/β^2 ≤ X*‖kinetic v.2.1‖ :=
    le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h.drift (norm_nonneg _))
  have he := mul_le_mul_of_nonneg_right h.decay (norm_nonneg (kinetic v.2.1))
  have hg := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 7) hx)
    (show 0 ≤ Real.exp (-η*A)*Z by positivity)
  unfold compressionCost
  linarith only [hh,hc,he,hg]

theorem total (v : Input) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hZ : 0 ≤ Z) :
    (1+rowGain m A d C ε)^n*(compressionCost K β A η Z v + t*basicCost q A d C ε H T (2*Z)) ≤
      X^(6*n+7)*(‖kinetic v.2.1‖+t*H+Real.exp (-η*A)*(T+2*Z)) := by
  have hA := zero_le_one.trans h.length
  have hg : 0 ≤ 1+rowGain m A d C ε :=
    add_nonneg zero_le_one (rowGain_nonneg _ _ h.preimage hA)
  have hp : 0 ≤ compressionCost K β A η Z v := by
    unfold compressionCost
    positivity
  have hb := basicCost_nonneg (ε := ε) q d h.preimage hA hH hT (by positivity : 0 ≤ 2*Z)
  have hx : 0 ≤ X := by linarith only [h.large]
  rw [pow_add,pow_mul,mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ hg h.gain n) ?_
    (add_nonneg hp (mul_nonneg ht hb)) (by positivity)
  refine (add_le_add (h.compression v hZ) (mul_le_mul_of_nonneg_left
    (h.basic hH hT hZ) ht)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ X^7*Real.exp (-η*A)*(T+Z) by positivity)
  linarith only [h₁]

end Envelope

end Gauge
end Critical.Shield.Method.Vary
