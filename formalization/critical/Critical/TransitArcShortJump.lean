import Critical.TransitArcShortTest

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShortJumpInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcShortJumpSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

structure ShortCell (p : Cover w) (i : Fin p.n)
    (d e d' e' : Modes.Sample Ω) (a L : Coordinates.Kinetic) (t u H : ℝ) (z : Ω) : Prop where
  start : LocalUnit (replayQuotient d d' a L t u z) (p.center i) w H
  stop : LocalUnit (replayQuotient e e' a L t u z) (p.center i) w H
  first : LocalUnit (reaction e t a z) (p.center i) w H
  last : LocalUnit (reaction d' t (a+u • L) z) (p.center i) w H
  before : LocalAction (replayIncrement d e z) (p.center i) w H
  after : LocalAction (replayIncrement d' e' z) (p.center i) w H
  between : LocalAction (replayIncrementSlope d e d' e' u z) (p.center i) w H

theorem ShortCell.bound (k : ShortCell p i d e d' e' a L t u H z)
    (hw : 0 < w) (hu : w ≤ 1) (ha : ‖a‖ ≤ 1/8) (hh : 0 ≤ H) (he : w^2 = t) :
    |replayRead p i d d' a L t u z| ≤ 64*H ∧
    |replayJump p i d e d' e' a L t u z| ≤ 12*H^3 := by
  refine ⟨short_read hw hu ha hh k.start he,?_⟩
  subst t
  have hf : |replayTerms p i d e d' e' a L (w^2) u z| ≤ 3*(w^6*H^3) := by
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (short_test hw hh k.stop k.last k.after)
        (short_test hw hh k.first k.last k.between)))
      (short_test hw hh k.first k.start k.before)).trans_eq ?_)
    ring
  rw [replayJump,replay_tile,neg_div,abs_neg,mul_div_right_comm,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (refSum (w^2) a 0)^2/w^2)]
  refine (mul_le_mul (short_factor hw hu ha) hf (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

end Critical.LinearFlow.Meter
