import Critical.OriginMatrixSymbols
import Critical.OriginMassShift

/-! The derivative of the kinetic Hamiltonian multiplied on the
right by the free screened inverse is a bounded Fourier multiplier.
These bounds also apply to both commutators with a short mode. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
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
local notation "State" => Trajectory.Body
open TwoLoop.Return.Difference.GreenJet
variable {Q : KineticMatrix}

def jetFree (v : State) (Q : KineticMatrix) (hq : matrixCube Q (1/8))
    (t : ℝ) (ht : 0 < t) : Op :=
  torusFourierMultiplier (L := 1) (fun j => (symbol (G v) Q t j:ℂ))
    (show 0 ≤ 8*‖Trajectory.Body.kinetic v‖ by positivity)
    (fun j => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact symbol_bound (norm_nonneg _) (cube v le_rfl) hq ht j)

theorem jetFree_translated (v : State) (hq : matrixCube Q (1/8)) (ht : 0 < t) :
    Translated (jetFree v Q hq t ht) 0 (symbol (G v) Q t) := by
  intro u j
  rw [zero_add,jetFree,torusFourierMultiplier_repr]

theorem kinetic_action (v : State) (hq : matrixCube Q (1/8))
    (ha : a.a = matrixHeat Q hq) (z : Z) (j : I) :
    kineticJet v (correctionAt a z j) =
      jetFree v Q hq a.S a.positive (a.field z (e j)) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  rw [kineticJet_repr,jetFree,torusFourierMultiplier_repr]
  have hs := Outer.Modulation.translated_short a hq ha (a.field z (e j)) i
  rw [zero_add] at hs
  rw [correctionAt,hs,symbol,Complex.ofReal_mul,mul_assoc]
  rfl

theorem jetFree_smooth (v : State) (hq : matrixCube Q (1/8)) (ht : 0 < t)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    SmoothAt (shift k) (jetFree v Q hq t ht) (Real.sqrt t)
      (100000*‖Trajectory.Body.kinetic v‖) := by
  have hh (j : I) := changes (norm_nonneg _) (cube v le_rfl) hq ht j k hk
  have hf := jetFree_translated v hq ht
  have hn := norm_nonneg (Trajectory.Body.kinetic v)
  constructor
  · apply hf.norm (by positivity)
    intro j
    exact (symbol_bound hn (cube v le_rfl) hq ht j).trans (by linarith only [hn])
  · apply (hf.next k).norm (by positivity)
    intro j
    rw [mul_comm (Real.sqrt t)]
    exact (hh j).1.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hn]) (Real.sqrt_nonneg _))
  · apply (hf.twice k).norm (by positivity)
    intro j
    have he := (hh (k+j)).2
    rw [show k+j-k=j by abel] at he
    rw [Real.sq_sqrt ht.le,mul_comm t,show ∀ x y z : ℝ, x-y-(y-z) = x-2*y+z by intros;ring]
    exact he

theorem correction_eq (z : Z) (j : I) :
    (correctionAt a z j : H) = liftOp a z (e j) := by
  have hh := wave_formula a z j
  rw [waveAt,Submodule.coe_add,plane_eq] at hh
  exact add_left_cancel hh

def matrixQuad (v : State) (j : I) (z : Z) :=
  ⟪kineticJet v (correctionAt a z j),(correctionAt a z j:H)⟫_ℂ

theorem jet_cost (v : State) (hq : matrixCube Q (1/8))
    (ha : a.a = matrixHeat Q hq) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hx : ShiftTests P a.field k (Real.sqrt a.S) D)
    (hy : ShiftTests P (liftOp a) (-k) (Real.sqrt a.S) C) :
    Majorized P (deltaC (matrixQuad a v) k)
      (4*a.S*(4*(100000*‖Trajectory.Body.kinetic v‖*D))*C) := by
  have hu := jetFree_smooth v hq a.positive (negative_small k hk)
  unfold ShiftTests at hy
  rw [neg_neg] at hy
  have hc := (hx.left (fun _ => hu) (Real.sqrt_nonneg _) (by positivity)).cost hy (shift_dual k)
  rw [Real.sq_sqrt a.positive.le] at hc
  have hh : deltaC (matrixQuad a v) k = fun z =>
      secondPair (shift (-k)) (shift k) (jetFree v Q hq a.S a.positive * a.field z)
        (liftOp a z) (e k) (e (-k)) := by
    funext z
    simp only [deltaC,matrixQuad,kinetic_action a v hq ha,correction_eq,
      secondPair,shift_apply,neg_add_cancel,add_neg_cancel,add_zero,ContinuousLinearMap.mul_apply]
  rw [hh]
  exact hc

end Critical.Shield.Method.Vary.Gauge.Shot
