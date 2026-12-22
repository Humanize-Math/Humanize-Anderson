import Critical.TransitArcSideColumn

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcSideReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcSideReadSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

theorem side_read (b : ReplayPair d d' G G' a L w t δ B X u)
    (g : ReplayPair e e' G G' a L w t δ B X u)
    (v : ReplayRate δ B C κ) (hc : C ≤ X) (hr : 0 ≤ R)
    (hd : LocalMatch (d.V z) (e.V z') (p.center i) (R/2))
    (he : LocalMatch (d'.V z) (e'.V z') (p.center i) (R/2))
    (ht : w^2 = t) (hi : 1/t ≤ X) :
    |replayRead p i d d' a L t u z| ≤ X^79/2 ∧
    |replayRead p i d d' a L t u z - replayRead p i e e' a L t u z'| ≤
      X^79/2*replayTail κ R w := by
  obtain ⟨h₁,h₂⟩ := side_column b g v hc hr hd he
  have hp := side_factor b ht hi
  have hw := b.width
  have ha : 0 ≤ (refSum t a 0)^2/w^2 := by positivity
  have hs (d e : Modes.Sample Ω) (z : Ω) :
      replayRead p i d e a L t u z = (refSum t a 0)^2/w^2*replayColumn p i d e a L t u z := by
    rw [replayRead,replay_read,replayColumn,div_mul_eq_mul_div]
  rw [hs,hs e e',← mul_sub,abs_mul,abs_mul,abs_of_nonneg ha]
  refine ⟨(mul_le_mul_of_nonneg_left h₁ ha).trans hp,?_⟩
  refine (mul_le_mul_of_nonneg_left h₂ ha).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp replayTail_pos.le

end Critical.LinearFlow.Meter
