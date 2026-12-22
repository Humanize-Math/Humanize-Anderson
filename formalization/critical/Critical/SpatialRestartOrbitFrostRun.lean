import Critical.SpatialRestartOrbitFrostClaim
import Critical.TransitArcScalarInputs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostRunPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1570000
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

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)


/-- Both readings are based on one common event. Only the tested trajectories
with already controlled prices enter the return estimate. -/
def Recheck {b : ℝ → State} {r : ℝ} (d : Board s (-A,b r,0) N θ M)
    (p : FlatBoard d.room.self_of_nhds θ D₀) (L : Coordinates.Kinetic)
    (J R C₀ U H v σ f d₀ : ℝ) : Prop :=
  let e := arcDirection b r v (σ • L)
  let r₀ := Tangent.Radii.radius N A θ 0
  let X := readingVelocity r₀ (b r).2.1 e
  let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
  let S := N^(1/50:ℝ)
  let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
  let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
  ∀ a ≥ σ, early a → late a →
    d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
    ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
    d.ActualRows p e a C₀ (endCharge C₀ R U) H → d.ReturnedSamples p e a

def ReturnBoards (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (B R J C₀ U θ M f d₀ H D₀ N : ℝ) : Prop :=
  ∀ {A y r v σ : ℝ} {s : Gauge W φ m B A} {b : ℝ → State} {L : Coordinates.Kinetic},
    s.OrbitSite b r v y N σ J R C₀ L →
    ∃ (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.good = p.good ∧ d.DecisionSignals ∧ d.SensorLine ∧ d.Recheck (b:=b) (r:=r) p L J R C₀ U H v σ f d₀

def FrostRuns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) : Prop :=
  ∀ᶠ J in atTop, ∀ C₀ ≥ (0:ℝ), ∀ U ≥ (0:ℝ), ∀ η > (0:ℝ),
    ∃ θ M : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ c > (0:ℝ), ∀ F ≥ (0:ℝ), ∀ G ≥ (0:ℝ),
      ∃ f d₀ H D₀ : ℝ, 0 < f ∧ f ≤ c ∧ F ≤ d₀ ∧ G ≤ H ∧
        ∀ᶠ N in atTop, ReturnBoards W φ m B R J C₀ U θ M f d₀ H D₀ N

variable {C₀ U f d₀ H : ℝ}

/-- The event may depend on the input, the grid and the direction. -/
theorem return_boards (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hb : β ≤ 1/100000000) (hθ : 0 < θ) (hu : θ ≤ 1)
    (hM : 0 < M) (hD : 0 < D₀) :
    ∀ᶠ N in atTop,
      (∀ {A y r v σ : ℝ} {s : Gauge W φ m B A} {b : ℝ → State} {L : Coordinates.Kinetic},
        s.OrbitSite b r v y N σ J R C₀ L →
        ∀ (fit : Fit N A θ) (p : FlatGrid A β θ)
          (hw : ∀ᶠ u in 𝓝 (-A,b r,(0:State)), s.Room u)
          (hr : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
            Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N M))
          (ht : Prepared p.cells (annulus A θ) A (Tangent.Radii.window A D₀)),
          ∃ E : Set (ℕ → Ω), ∃ he : MeasurableSet E,
            let d := createAt fit hb hw hr he s.grid.k le_rfl
              (fun _ hi => (s.scheduled fit hb hi.le).bound)
            let z := FlatBoard.create hw.self_of_nhds p ht hw he
            d.DecisionSignals ∧ d.SensorLine ∧ d.Recheck (b:=b) (r:=r) z L J R C₀ U H v σ f d₀) →
        ReturnBoards W φ m B R J C₀ U θ M f d₀ H D₀ N := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.1
    ((Tangent.Radii.fits hθ hu).and ((flat_grid q.beta hb).and (FlatGrid.prepared q.beta hθ hD)))
  filter_upwards [eventually_ge_atTop A₀,Tangent.Radii.fits hθ hu,Tangent.Radii.prepared hθ hM]
    with N hn hfit hready
  intro he A y r v σ s b L e
  have fit := hfit e.lower e.upper
  obtain ⟨hm,hp,hq⟩ := h₀ A (hn.trans e.lower)
  obtain ⟨p⟩ := hp (hm le_rfl (by linarith only [s.pos]))
  obtain ⟨E,hE,hs,hl,hcheck⟩ := he e fit p e.free.around (hready fit) (hq p)
  exact ⟨createAt fit hb e.free.around (hready fit) hE s.grid.k le_rfl
      (fun _ hi => (s.scheduled fit hb hi.le).bound),
    FlatBoard.create e.free.around.self_of_nhds p (hq p) e.free.around hE,
    rfl,hs,hl,hcheck⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
