import PaperAlignment.AmplitudeReadings
import PaperAlignment.AmplitudePhysical

/-! The integer strip carries the measured terminal system, the original
scalar drift, and a single direction for all bounded damped tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeIntegerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [StandardBorelSpace Ω] [Nonempty Ω]
open Amplitude (scalarPath varianceSpeed)
variable {c Q E : ℝ} {a₀ : State}

def IntegerDirection (s : Gauge W φ m B n) (L c Q d C θ M E : ℝ) (a₀ : State) : Prop :=
  ∃ (b₀ : Gauge.Board s ((-L, Amplitude.state c Q d, a₀) : Input) n θ M) (u₀ : ℝ) (v : State),
    let K := 184*(1+C)
    v.2.2 = (-u₀) • scalarLine ∧
    (∃ (a b : ℝ) (ρ : State),
      let X := Tangent.Match.trial a b (d*Real.sqrt Q) (1,ρ)
      v = reverseVelocity (Tangent.Radii.radius n n θ 0) (d*Real.sqrt Q) X ∧
      b₀.LastReadings X C ∧
      ∀ j ≤ Tangent.Radii.count n n θ, b₀.physicalReadings.D j X ≤
        4*(1+C)*(d*Real.sqrt Q*(n:ℝ)^(-1/50:ℝ))*
          (Tangent.Radii.radius n n θ 0/Tangent.Radii.radius n n θ j)^(1/4:ℝ)) ∧
    |u₀| ≤ (4*K)*Q*(n:ℝ)^(-1/200:ℝ) ∧
    |varianceSpeed Q d u₀ v + (2*Real.pi^2)⁻¹*Q^2| ≤
      (4*Tangent.cost C+4*K)*Q^2*(n:ℝ)^(-1/200:ℝ) ∧
    ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      let F := (s.endShot b₀.fit b₀.small).detectorMean (((n:ℝ)^70)⁻¹) f
      Filter.limsup (fun t : ℝ =>
        dist (F (scalarPath a₀ L c Q d u₀ v t)) (F ((-L, Amplitude.state c Q d, a₀) : Input)) / |t|)
        (𝓝[≠] 0) ≤ Real.exp (-(n:ℝ)/100)

theorem integer_direction {s : Gauge W φ m B n}
    {b₀ : Gauge.Board s ((-L, Amplitude.state c Q d, a₀) : Input) n θ M} {u₀ : ℝ} {v : State} (hn : 1 ≤ (n:ℝ))
    (h : b₀.FourDirection C E L c Q d a₀ u₀ v) :
    IntegerDirection s L c Q d C θ M E a₀ :=
  ⟨b₀,u₀,v,h.1,h.terminal,h.2.2.1,h.2.2.2.1,h.2.2.2.2 n hn (by linarith)⟩

theorem SymmetricStrip.integer_site (h : SymmetricStrip W φ m B J R n C θ M E)
    {Z : ℝ} (hs : Site W φ m B J R n Z n ((-L, Amplitude.state c Q d, a₀) : Input))
    (hn : 1 ≤ (n:ℝ)) (hd : 0 < d) (hu : d ≤ 2) (hQ : 0 < Q) :
    Nonempty (Gauge W φ m B n) ∧ ∀ s : Gauge W φ m B n,
      IntegerDirection s L c Q d C θ M E a₀ := by
  have ha : ActiveCenter W φ m B J R n n ((-L, Amplitude.state c Q d, a₀) : Input) := by
    refine ⟨by linarith,?_⟩
    intro he
    exact (he.self_of_nhdsWithin hs.range) ⟨Z,hs⟩
  have hh := h n ⟨by linarith,by linarith⟩ _ hs.range ha
  dsimp only at hh
  generalize heA : max (n:ℝ) (n:ℝ) = A at hh
  have he : A = (n:ℝ) := heA.symm.trans (max_self _)
  clear heA
  subst A
  refine ⟨hh.1,?_⟩
  intro s
  obtain ⟨b₀,hb⟩ := hh.2 s
  obtain ⟨u,v,hv⟩ := hb L c Q d a₀ rfl hd hu hQ
  exact integer_direction hn hv

#print axioms SymmetricStrip.integer_site
end Critical.Shield.Method.Vary
