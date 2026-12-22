import Critical.TransitFlatResidue
import Critical.AnnulusPointPass

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatCenteredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


variable {h : s.Room w} {Γ I : Type} [MeasurableSpace Γ]


variable [StandardBorelSpace Ω] [Nonempty Ω]



namespace FlatTape
local notation "Column" => Tangent.Match.Velocity MatrixData
variable (d : FlatTape h Γ I)

open TwoLoop.Return.Difference

open scoped ENNReal
variable {X : Column} {H : ℝ} {i : ℕ}

def fluctuation (i : ℕ) (X : Column) (H : ℝ) :=
  let p := d.plan
  let T := d.rows d.bill
  p.R*(p.b*T.D i X + |T.b i X|/p.g) + p.a*p.ζ*H/2

def LocalMoment (i : ℕ) (X : Column) (H : ℝ) : Prop :=
  ∀ x, eLpNorm (d.residue (i+1) X x) 128 (d.pointLaw (i+1)) ≤
    ENNReal.ofReal (d.fluctuation i X H)

variable {d}

theorem LocalMoment.step (hr : d.LocalMoment i X H) (hm : d.MeanStep i X H)
    (hi : i < d.plan.J) (hc : Reading.charge ≤ d.plan.C)
    (hs : Reading.charge * d.plan.g ≤ d.plan.ζ/2) (hh : 0 ≤ H)
    (he : d.plan.d i = ((Real.exp (d.atTime (i+1))/Real.exp (d.atTime i))^2)⁻¹) :
    let T := d.rows d.bill
    let b := d.plan
    T.D (i+1) X ≤ b.R*(b.b*T.D i X + |T.b i X|/b.g) +
      b.C*(|T.m (i+1) X|+‖T.z (i+1) X‖+b.d i*T.F i X) + b.a*b.ζ*H := by
  intro T b
  have hD : 0 ≤ T.D i X := ENNReal.toReal_nonneg
  have hF : 0 ≤ T.F i X := d.F_nonnegative i X
  have hf : T.F (i+1) X ≤ b.d i*T.F i X + b.a*b.g*H := by
    have hu := (d.signal_valid X i hi.le).transport (g:=d.signal (i+1) X)
      (sq_pos_of_pos (Real.exp_pos (d.atTime i))) (sq_pos_of_pos (Real.exp_pos (d.atTime (i+1)))) hm.projected
    rw [← div_pow,← inv_div,inv_pow] at hu
    unfold T b
    rw [d.signal_fourth,d.signal_fourth,he]
    exact hu
  have hz : 0 ≤ d.fluctuation i X H := by
    change 0 ≤ b.R*(b.b*T.D i X + |T.b i X|/b.g) + b.a*b.ζ*H/2
    exact add_nonneg (mul_nonneg b.loss (add_nonneg (mul_nonneg b.step hD)
      (div_nonneg (abs_nonneg _) b.coupling.le)))
      (div_nonneg (mul_nonneg (mul_nonneg b.factor b.seed) hh) (by norm_num))
  have hd := d.charge_residue (i+1) hi X hz hr
  have hf' : d.meanBill X (i+1) ≤
      |T.m (i+1) X|+‖T.z (i+1) X‖+b.d i*T.F i X + b.a*b.g*H :=
    (add_le_add le_rfl hf).trans_eq (add_assoc _ _ _).symm
  have hu : Reading.charge * d.meanBill X (i+1) ≤
      b.C*(|T.m (i+1) X|+‖T.z (i+1) X‖+b.d i*T.F i X) + b.a*b.ζ*H/2 := by
    refine (mul_le_mul_of_nonneg_left hf' Reading.charge_nn).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hc
      (add_nonneg (by positivity) (mul_nonneg (b.scale i hi).1 hF))) ?_
    exact (le_of_eq (by ring : Reading.charge * (b.a*b.g*H) = Reading.charge*b.g*(b.a*H))).trans
      ((mul_le_mul_of_nonneg_right hs (mul_nonneg b.factor hh)).trans_eq (by ring))
  refine hd.trans ((add_le_add le_rfl hu).trans_eq ?_)
  change b.R*(b.b*T.D i X + |T.b i X|/b.g) + b.a*b.ζ*H/2 + _ = _
  ring

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
