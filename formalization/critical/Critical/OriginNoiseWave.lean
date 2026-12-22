import Critical.OriginMassPrior

/-! A multiplication perturbation has zero undressed kinetic
reading, even before averaging. A small lift of either exterior
wave is thus present in every term contributing to this column. -/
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

def sandwiched (X : Z → Op) (k : I) (z : Z) :=
  quadratic (X z) (waveAt a z k : H)

theorem multiplier_tested {X : Z → Op} (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hx : ∀ z, ‖X z‖ ≤ D) (hc : ∀ z, bracket (shift (-k)) (X z) = 0)
    (hp : ShiftTests P (liftOp a) k r C) (hm : ShiftTests P (liftOp a) (-k) r C) :
    Majorized P (deltaC (sandwiched a X) k) (16*r^2*D*C*(2+C)) := by
  have h₀ (l : I) := tested_unit P (shift (-l)) (e l)
    ((torusOperatorMode_orthonormal 1).norm_eq_one l).le hr
  unfold ShiftTests at hm
  rw [neg_neg] at hm
  have he := h₀ (-k)
  rw [neg_neg] at he
  have ht (z) : SmoothAt (shift (-k)) (X z) r D := by
    refine ⟨hx z,?_,?_⟩
    · rw [hc,norm_zero]; positivity
    · rw [double,hc,bracket,zero_mul,mul_zero,sub_zero,norm_zero]; positivity
  have hb := ((hp.left ht hr hd).cost (he.add hm) (shift_dual k)).add
    (((h₀ k).left ht hr hd).cost hm (shift_dual k))
  have hh : deltaC (sandwiched a X) k = fun z =>
      secondPair (shift (-k)) (shift k) (X z * liftOp a z) (1+liftOp a z) (e k) (e (-k)) +
      secondPair (shift (-k)) (shift k) (X z * 1) (liftOp a z) (e k) (e (-k)) := by
    funext z
    have hz : secondPair (shift (-k)) (shift k) (X z) 1 (e k) (e (-k)) = 0 := by
      rw [second_pair (shift_dual k)]
      simp only [double,hc,bracket_one]
      simp [bracket]
    simp only [deltaC,sandwiched,quadratic,wave_formula,secondPair,shift_apply,
      neg_add_cancel,add_neg_cancel,add_zero,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,map_add,
      inner_add_left,inner_add_right] at hz ⊢
    linear_combination hz
  rw [hh]
  convert hb using 1
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
