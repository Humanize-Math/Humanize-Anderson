import Critical.TransitArcReplayCut

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayIdentityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayIdentitySep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}
private theorem cell_smul (b : Cover w) (i : Fin b.n) (l : ℂ) (u : E₀) :
    slice b i (l • u) = l • slice b i u := by
  apply Lp.ext
  filter_upwards [slice_ae b i (l • u),slice_ae b i u,Lp.coeFn_smul l u,
    Lp.coeFn_smul l (slice b i u)] with z hz hu he hi
  rw [hz,hi,Pi.smul_apply,hu]
  by_cases hh : z ∈ b.label ⁻¹' ({i} : Set (Fin b.n))
  · rw [indicator_of_mem hh,indicator_of_mem hh]
    exact he
  · rw [indicator_of_not_mem hh,indicator_of_not_mem hh,smul_zero]


def replayIncrement (d e : Modes.Sample Ω) (z : Ω) : Op := e.V z-d.V z

def replayIncrementSlope (d e d' e' : Modes.Sample Ω) (u : ℝ) (z : Ω) : Op :=
  ((u⁻¹:ℝ):ℂ) • (replayIncrement d' e' z - replayIncrement d e z)

theorem replayIncrementSlope_eq (d e d' e' : Modes.Sample Ω) (u : ℝ) (z : Ω) :
    replayIncrementSlope d e d' e' u z = replaySlope e e' u z - replaySlope d d' u z := by
  rw [replayIncrementSlope,replayIncrement,replayIncrement,sub_sub_sub_comm,smul_sub]
  rfl

def replayTerms (p : Cover w) (i : Fin p.n)
    (d e d' e' : Modes.Sample Ω) (a L : Coordinates.Kinetic) (t u : ℝ) (z : Ω) :=
  replayCut p i (replayIncrement d' e' z) (replayQuotient e e' a L t u z)
    (reaction d' t (a+u • L) z) +
  replayCut p i (replayIncrementSlope d e d' e' u z) (reaction e t a z)
    (reaction d' t (a+u • L) z) +
  replayCut p i (replayIncrement d e z) (reaction e t a z) (replayQuotient d d' a L t u z)

theorem replay_tile (p : Cover w) (i : Fin p.n)
    (d e d' e' : Modes.Sample Ω) (a L : Coordinates.Kinetic) (t u : ℝ) (z : Ω) :
    u⁻¹*(Drop.tile p (fun _ => d') (fun _ => e') 0 t (a+u • L) i z -
      Drop.tile p (fun _ => d) (fun _ => e) 0 t a i z) =
      -((refSum t a 0)^2*replayTerms p i d e d' e' a L t u z)/w^2 := by
  simp only [replayTerms,replayIncrementSlope,replayIncrement,replayQuotient,
    replayCut,Drop.tile,Drop.shift_price,Drop.cut,Drop.correction,quadratic,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,cell_smul,slice_sub,map_smul,
    map_sub,inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.sub_re]
  ring

theorem replay_read (p : Cover w) (i : Fin p.n)
    (d d' : Modes.Sample Ω) (a L : Coordinates.Kinetic) (t u : ℝ) (z : Ω) :
    u⁻¹*(Drop.cellRead p d' t (a+u • L) i z-Drop.cellRead p d t a i z) =
      (refSum t a 0)^2*(⟪slice p i unitVector,replayQuotient d d' a L t u z unitVector⟫_ℂ).re/w^2 := by
  simp only [Drop.cellRead,Drop.shift_price,replayQuotient,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,inner_smul_right,inner_sub_right,Complex.re_ofReal_mul,
    Complex.sub_re]
  ring

end Critical.LinearFlow.Meter
