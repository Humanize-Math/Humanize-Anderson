import Critical.OriginNoiseStart

/-! A sharper variation bound when the multiplier has a small
second moment on individual modes. Only the term with two lifted
waves uses its deterministic cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}

theorem mixed_test {X : Z → Op} (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hx : ∀ z, ‖X z‖ ≤ D) (hc : ∀ z, bracket (shift (-k)) (X z) = 0)
    (hy : ∀ z f g, ⟪X z f,g⟫_ℂ = ⟪f,X z g⟫_ℂ)
    (hp : ShiftTests P (liftOp a) k r C) (hm : ShiftTests P (liftOp a) (-k) r C)
    (hq : ShiftTests P X k r t) (hn : ShiftTests P X (-k) r t) :
    Majorized P (deltaC (sandwiched a X) k) (16*r^2*D*C^2+8*r^2*t*C) := by
  unfold ShiftTests at hm hn
  rw [neg_neg] at hm hn
  have ht (z) : SmoothAt (shift (-k)) (X z) r D := by
    refine ⟨hx z,?_,?_⟩
    · rw [hc,norm_zero]; positivity
    · rw [double,hc,bracket,zero_mul,mul_zero,sub_zero,norm_zero]; positivity
  have hb := ((hp.left ht hr hd).cost hm (shift_dual k)).add
    ((hq.cost hm (shift_dual k)).add (hp.cost hn (shift_dual k)))
  have hh : deltaC (sandwiched a X) k = fun z =>
      secondPair (shift (-k)) (shift k) (X z * liftOp a z) (liftOp a z) (e k) (e (-k)) +
      (secondPair (shift (-k)) (shift k) (X z) (liftOp a z) (e k) (e (-k)) +
      secondPair (shift (-k)) (shift k) (liftOp a z) (X z) (e k) (e (-k))) := by
    funext z
    have hz : secondPair (shift (-k)) (shift k) (X z) 1 (e k) (e (-k)) = 0 := by
      rw [second_pair (shift_dual k)]
      simp only [double,hc,bracket_one]
      simp [bracket]
    simp only [deltaC,sandwiched,quadratic,wave_formula,secondPair,shift_apply,
      neg_add_cancel,add_neg_cancel,add_zero,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,map_add,
      inner_add_left,inner_add_right,hy] at hz ⊢
    linear_combination hz
  rw [hh]
  convert hb using 1
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
