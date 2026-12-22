import Critical.TransitArcReplayLocal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayLocalizedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayLocalizedSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

namespace ReplayPair
variable (p : ReplayPair d e G G' a L w t δ B X u)
include p

theorem localized (b : ReplayRate δ B C κ) (hc : C ≤ X) (hr : 0 ≤ R)
    (hd : LocalMatch (d.V z) (d.V z') y (R/2))
    (he : LocalMatch (e.V z) (e.V z') y (R/2)) :
    let S := reaction d t a
    let T := reaction e t (a+u • L)
    let Q := replayQuotient d e a L t u
    let F := replayTail κ R w
    ReplayLocal (S z) (S z') y w (X^25) F ∧
    ReplayLocal (T z) (T z') y w (X^25) F ∧
    ReplayLocal (Q z) (Q z') y w (X^25) F := by
  intro S T Q F
  have hp := p.pos
  have hm := p.value_norm.trans p.fund
  have hB : B ≤ B+B := le_add_of_nonneg_right b.allowance
  have hS : Rapid (S z) w C κ := by
    intro x f hf
    exact b.rate p.width p.unit p.pi p.time p.cube z p.kinetic
      (fun {_ _} g hg => Prepared.mono (p.first z) hB g hg) (p.safe.relax p.relax) hf
  have hT : Rapid (T z) w C κ := by
    intro x f hf
    exact b.rate p.width p.unit p.pi p.time p.cube' z p.kinetic'
      (fun {_ _} g hg => Prepared.mono (p.last z) hB g hg) (p.safe'.relax p.relax) hf
  have hu : X^8 ≤ X^25 := pow_le_pow_right₀ p.one (by decide)
  have hv (v : Ω) := (p.base v).trans p.fund
  have hw (v : Ω) := (p.second v).trans p.ample
  have hy (v : Ω) := (p.slope_bound v).trans p.fund
  have hc' := hc.trans p.fund
  refine ⟨replay_regular p.large p.unit p.width p.safe hm (hv z) (hv z') hd hS
      b.cost hc' b.decay hr,
    replay_regular p.large p.unit p.width p.safe' hm (hw z) (hw z') he hT
      b.cost hc' b.decay hr,
    (p.derivative_norm z).trans hu,(p.derivative_norm z').trans hu,
    replay_symmetric p.safe p.safe' z,replay_symmetric p.safe p.safe' z',?_⟩
  intro f hf
  have hT' := (p.safe'.solve z').2.trans hm
  have hh : 0 ≤ approxFee (replayPrice X) C (1/X^3) := by
    have h₁ := replayPrice_nonneg hp.le
    have h₂ := b.cost
    unfold approxFee
    positivity
  have h₁ := replay_piece p.large p.unit p.width hT' (hw z) (hw z') he
    (p.quotient_rapid b z) hh (replay_fee_le p.large hc) le_rfl hr f hf
  have h₂ := replay_piece p.large p.unit p.width hT' (hy z) (hy z') (replay_match hd he u)
    hS b.cost hc' (half_le_self b.decay.le) hr f hf
  have h₃ := replay_piece p.large p.unit p.width (p.derivative_norm z') (hv z) (hv z')
    hd hS b.cost hc' (half_le_self b.decay.le) hr f hf
  unfold Q F
  rw [replay_delta p.safe p.safe']
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

end ReplayPair
end Critical.LinearFlow.Meter
