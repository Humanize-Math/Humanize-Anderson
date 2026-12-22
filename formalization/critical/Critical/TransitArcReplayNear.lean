import Critical.TransitArcReplayIdentity

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayNearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayNearSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

theorem replay_inside_slope {f g : E₀} (hf : Inside f y w) (hg : Inside g y w)
    (r : ℂ) : Inside (r • (f-g)) y w := by
  filter_upwards [hf,hg,Lp.coeFn_smul r (f-g),Lp.coeFn_sub f g] with x hx hx' he hh
  intro h
  rw [he,Pi.smul_apply,hh,Pi.sub_apply,hx h,hx' h,sub_zero,smul_zero]

theorem replay_impulse (h : ReplayPair d d' G G' a L w t δ B X u)
    (g : ReplayPair e e' G G' a L w t δ B X u)
    (hw : w ≤ R/2)
    (hd : LocalMatch (d.V z) (d.V z') y (R/2))
    (he : LocalMatch (e.V z) (e.V z') y (R/2))
    (hd' : LocalMatch (d'.V z) (d'.V z') y (R/2))
    (he' : LocalMatch (e'.V z) (e'.V z') y (R/2))
    (hs : ∀ f, Inside f y w → Inside (replayIncrement d e z f) y (2*w))
    (hs' : ∀ f, Inside f y w → Inside (replayIncrement d' e' z f) y (2*w)) :
    ReplayInsertion (replayIncrement d e z) (replayIncrement d e z') y w (X^25) ∧
    ReplayInsertion (replayIncrement d' e' z) (replayIncrement d' e' z') y w (X^25) ∧
    ReplayInsertion (replayIncrementSlope d e d' e' u z)
      (replayIncrementSlope d e d' e' u z') y w (X^25) := by
  have hp := h.pos
  have hh : 4*X ≤ X^25 := by
    refine le_trans (b := X^2) ?_ (pow_le_pow_right₀ h.one (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h.large) hp.le
  have hu : X+X ≤ X^25 := by linarith only [hh,hp]
  have hi {f : E₀} (hf : Inside f y w) : Inside f y (R/2) := by
    filter_upwards [hf] with x hx
    exact fun h => hx (fun h' => h (Metric.closedBall_subset_closedBall hw h'))
  have h₀ : LocalMatch (replayIncrement d e z) (replayIncrement d e z') y w := by
    intro f hf
    rw [replayIncrement,replayIncrement,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sub_apply,hd f (hi hf),he f (hi hf)]
  have h₁ : LocalMatch (replayIncrement d' e' z) (replayIncrement d' e' z') y w := by
    intro f hf
    rw [replayIncrement,replayIncrement,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sub_apply,hd' f (hi hf),he' f (hi hf)]
  refine ⟨⟨(norm_sub_le _ _).trans ((add_le_add (g.base z) (h.base z)).trans hu),h₀,hs⟩,
    ⟨(norm_sub_le _ _).trans ((add_le_add (g.second z) (h.second z)).trans
      (by linarith only [hh])),h₁,hs'⟩,?_,?_,?_⟩
  · rw [replayIncrementSlope_eq]
    exact (norm_sub_le _ _).trans ((add_le_add (g.slope_bound z) (h.slope_bound z)).trans hu)
  · intro f hf
    simp only [replayIncrementSlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      h₀ f hf,h₁ f hf]
  intro f hf
  rw [replayIncrementSlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
  exact replay_inside_slope (hs' f hf) (hs f hf) _

end Critical.LinearFlow.Meter
