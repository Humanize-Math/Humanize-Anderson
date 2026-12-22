import PaperAlignment.AmplitudeSpeed
import PaperAlignment.AmplitudeDetector

/-! All tests use a single scalar quadruple. The paths in this
statement are lines in the paper's variables, with d multiplying the
mass, noise amplitude and Laplacian *before* the screening steps. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudePointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def FourDirection (b₀ : Board s w N θ M) (C E L c Q d : ℝ) (a₀ : State) (u₀ : ℝ) (v : State) : Prop :=
  let K := 184*(1+C)
  v.2.2 = (-u₀) • scalarLine ∧
  Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1)
    (Shooting.axisRows b₀.physicalReadings) v ∧
  |u₀| ≤ (4*K)*Q*N^(-1/200:ℝ) ∧
  |varianceSpeed Q d u₀ v + (2*Real.pi^2)⁻¹*Q^2| ≤
    (4*Tangent.cost C+4*K)*Q^2*N^(-1/200:ℝ) ∧
  ∀ n : ℝ, 1 ≤ n → n ≤ 4*A → ∀ f : UnitTorusL2, ‖f‖ ≤ E →
    let F := (s.endShot b₀.fit b₀.small).detectorMean ((n^70)⁻¹) f
    Filter.limsup (fun t : ℝ =>
      dist (F (scalarPath a₀ L c Q d u₀ v t)) (F (-L,Amplitude.state c Q d,a₀)) / |t|)
      (𝓝[≠] 0) ≤ Real.exp (-A/100)

theorem scalar_direction (hw : w = (-L,Amplitude.state c Q d,a₀)) (hd : 0 < d) (hu : d ≤ 2)
    (hQ : 0 < Q) (hC : 0 ≤ C) (hv : v.2.2 = (-u₀) • scalarLine)
    (he : Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1)
      (Shooting.axisRows b₀.physicalReadings) v) (ht : b₀.ScalarTests v E) :
    b₀.FourDirection C E L c Q d a₀ u₀ v := by
  subst w
  refine ⟨hv,he,?_⟩
  obtain ⟨_,_,_,_,_,_,_,hq,hk,_⟩ := he
  have hn := zero_lt_one.trans b₀.fit.positive
  have hc : 0 ≤ Tangent.cost C := by unfold Tangent.cost; positivity
  obtain ⟨h₁,h₂⟩ := Amplitude.scalar_velocity (c:=c) (K:=184*(1+C))
    (η:=N^(-1/200:ℝ)) hd hu hQ.le hc (by positivity) (by positivity) hv hk hq
  refine ⟨h₁,h₂,?_⟩
  intro n hn h₀ f hf F
  obtain ⟨hl,hr,_⟩ := ht n hn h₀ f hf
  exact Amplitude.scalar_pointtest (F:=F) hd hQ hv hl hr

#print axioms scalar_direction
end Gauge.Board
end Critical.Shield.Method.Vary
