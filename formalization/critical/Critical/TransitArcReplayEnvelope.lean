import Critical.TransitArcReplayNear

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayEnvelopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayEnvelopeSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

def replayColumn (p : Cover w) (i : Fin p.n)
    (d d' : Modes.Sample Ω) (a L : Coordinates.Kinetic) (t u : ℝ) (z : Ω) :=
  (⟪slice p i unitVector,replayQuotient d d' a L t u z unitVector⟫_ℂ).re

theorem replay_envelope (h : ReplayPair d d' G G' a L w t δ B X u)
    (g : ReplayPair e e' G G' a L w t δ B X u)
    (b : ReplayRate δ B C κ) (hc : C ≤ X) (hw : w ≤ R/2)
    (hd : LocalMatch (d.V z) (d.V z') (p.center i) (R/2))
    (he : LocalMatch (e.V z) (e.V z') (p.center i) (R/2))
    (hd' : LocalMatch (d'.V z) (d'.V z') (p.center i) (R/2))
    (he' : LocalMatch (e'.V z) (e'.V z') (p.center i) (R/2))
    (hs : ∀ f, Inside f (p.center i) w → Inside (replayIncrement d e z f) (p.center i) (2*w))
    (hs' : ∀ f, Inside f (p.center i) w → Inside (replayIncrement d' e' z f) (p.center i) (2*w)) :
    let U := replayColumn p i d d' a L t u
    let V := replayTerms p i d e d' e' a L t u
    let F := replayTail κ R w
    |U z| ≤ X^25 ∧ |U z-U z'| ≤ X^25*F ∧
    |V z| ≤ 3*(X^25)^3 ∧ |V z-V z'| ≤ 6*(X^25)^3*F := by
  intro U V F
  have hr : 0 ≤ R := by linarith only [h.width,hw]
  have hF : 0 ≤ F := replayTail_pos.le
  obtain ⟨h₀,h₁,h₂⟩ := h.localized b hc hr hd hd'
  obtain ⟨g₀,_,g₂⟩ := g.localized b hc hr he he'
  obtain ⟨v₀,v₁,v₂⟩ := replay_impulse h g hw hd he hd' he' hs hs'
  obtain ⟨hU,hU'⟩ := h₂.cell_bounds h.width hF
  obtain ⟨h₃,h₄⟩ := v₁.test h.width hF g₂ h₁
  obtain ⟨h₅,h₆⟩ := v₂.test h.width hF g₀ h₁
  obtain ⟨h₇,h₈⟩ := v₀.test h.width hF g₀ h₂
  refine ⟨hU,hU',?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add h₃ h₅)) h₇).trans_eq (by ring))
  unfold V replayTerms
  rw [add_sub_add_comm,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₄ h₆)) h₈).trans_eq (by unfold F; ring))

end Critical.LinearFlow.Meter
