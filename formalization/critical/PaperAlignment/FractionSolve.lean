import Critical.TangentSweepTrials
import PaperAlignment.AmplitudeReadings
import PaperAlignment.AmplitudeCoupling

/-! A common measured trial provides the tensor decay for an even kernel
and the three scalar equations for a signed-permutation invariant kernel.
All measurements refer to the same fixed mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionSolveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Critical.Amplitude (axisRead scalarLine threeRows LastAxis)

open TwoLoop.Return.Difference
namespace Gauge.Board
variable (b₀ : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "V₀" => Tangent.Match.Velocity MatrixData


variable [StandardBorelSpace Ω] [Nonempty Ω]
open Amplitude (scalarPath varianceSpeed)
variable {c Q u₀ E : ℝ} {a₀ v : State}



def PreparedTrial (C : ℝ) : Prop :=
  let T := b₀.physicalReadings
  ∃ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64) (a b : ℝ),
    Matched (T.m 0) (T.b 0) C (leading w.2.1) N w.2.1.2.1 a b ∧
    b₀.SweepTrial h hg hq a b

variable {b₀}
open Shooting

theorem PreparedTrial.tensor (ht : b₀.PreparedTrial C) :
    ∃ v, Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1) b₀.physicalReadings v := by
  obtain ⟨h,hg,hq,a,b,hf,he,hi,ht,_⟩ := ht
  let p := b₀.fit
  let z := resolved h p hg hq he hf hi ht
  obtain ⟨ρ,⟨hρ,_,_,_,hq',hkin,_,hD⟩,_⟩ := z.T_decay
  have hh := (resolved_finish h p hg hq he hf hi ht ρ).mp hρ
  refine ⟨z.move ρ,a,b,ρ,hf,resolved_same h p hg hq he hf hi ht ρ,hh,?_⟩
  have hu : Trajectory.physicalSpeed w.2.1.2.1 (z.move ρ) = z.forward ρ := (z.signs ρ).symm
  rw [hu]
  exact ⟨resolved_scalar h p hg hq he hf hi ht ρ hρ,hq',hkin,hD⟩

theorem PreparedTrial.scalar (ht : b₀.PreparedTrial C)
    (hN : 10000*Amplitude.mixedCost ≤ N) (hp : w ∈ Plate β J A)
    (hφ : Amplitude.SymmetricKernel φ) (hm : Amplitude.SymmetricProbes m)
    (hd : Amplitude.SymmetricKernel m.d.φ) (hw : G w.2.1 = Amplitude.principal d) :
    ∃ (u : ℝ) (v : State), v.2.2 = (-u) • scalarLine ∧
      Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1)
        (Shooting.axisRows b₀.physicalReadings) v := by
  letI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hs := b₀.verified_columns hφ hm hd hw
  obtain ⟨h,hg,hq,a,b,hf,he,hi,ht,_⟩ := ht
  apply Shooting.axis_decay h b₀.fit hg hq he hf hi ht
  intro l x hz
  let X := Tangent.Match.trial a b w.2.1.2.1 (l,Amplitude.insert x)
  exact b₀.scalar_remainder hN hp X
    (hs.all l (l*a+x.1) (l*b+w.2.1.2.1*x.2.1) x.2.2) hz

#print axioms PreparedTrial.tensor
#print axioms PreparedTrial.scalar
end Gauge.Board
end Critical.Shield.Method.Vary
