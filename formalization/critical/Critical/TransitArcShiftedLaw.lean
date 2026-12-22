import Critical.TransitArcShiftedCost
import Critical.TransitArcShiftedLift
import Critical.TransitArcShiftedCell
import Critical.TransitArcPrefixShifted

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShiftLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth


open Meter.Drop

variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁} {n : ℕ}

def ShiftPrice (β C Z θ N : ℝ) : Prop :=
  regionalCost (shiftMoment β N) (Real.exp (C*N)*Real.exp (-(θ/16)*(Z*N)))
    (Real.exp (C*N)) (Z*N) (θ/16) ≤ (GridDrop.envelope β N)^2

variable {X Y : ℝ → Modes.Sample (ℕ → Ω)}

def ShiftTape (s : Gauge W φ m B N) (n : ℕ) (hn : n < s.grid.k)
    (d : GridDrop.Rates β C Z θ₁) (X Y : ℝ → Modes.Sample (ℕ → Ω)) (r : ℝ)
    (a L : Coordinates.Kinetic) (σ : ℝ) : Prop :=
  let c := s.grid.tiles n
  let t := s.grid.t (n+1)
  let w := s.dropBudget d n hn
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ ι : Cutoff,
    Nonempty (GridDrop.Lifted w W φ m ι s.grid n c (cellSlope c X r t a L σ h)) ∧
    Nonempty (GridDrop.Lifted w W φ m ι s.grid n c (insertionSlope c X Y r t a L σ h))

def ShiftMoments (s : Gauge W φ m B N) (n : ℕ) (X Y : ℝ → Modes.Sample (ℕ → Ω)) (r : ℝ)
    (a L : Coordinates.Kinetic) (σ : ℝ) : Prop :=
  let c := s.grid.tiles n
  let t := s.grid.t (n+1)
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i,
    (∫ z, (cellSlope c X r t a L σ h i z)^2 ∂law₀) ≤ shiftMoment β N ∧
    (∫ z, (insertionSlope c X Y r t a L σ h i z)^4 ∂law₀) ≤ Real.exp (β/4*N)

theorem ShiftTape.shifted {s : Gauge W φ m B N} {hn : n < s.grid.k}
    (h : s.ShiftTape n hn d X Y r a L σ) (hm : s.ShiftMoments n X Y r a L σ)
    (hw : ShiftPrice β C Z θ₁ N) :
    Shifted (s.dropBudget d n hn) (s.grid.tiles n) law₀ X Y r (s.grid.t (n+1))
      a L σ (GridDrop.envelope β N) := by
  constructor
  · filter_upwards [h,hm] with u hu he
    obtain ⟨ι,⟨F⟩,_⟩ := hu
    exact (F.square (V:=shiftMoment β N) (Real.exp_pos _).le (fun i => (he i).1)
      (measured_cells _ (Real.sqrt_pos.mpr (s.grid.pos _)) X r _ a L σ u)).trans hw
  filter_upwards [h,hm] with u hu he
  obtain ⟨ι,_,⟨F⟩⟩ := hu
  exact Or.inl (F.remote (Real.exp_pos _) (Real.exp_pos _) (fun i => (he i).2))

def PrefixShifts (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y : ℝ) (L : Coordinates.Kinetic) (σ : ℝ) (w : GridDrop.Rates β C Z κ) : Prop :=
  ShiftPrice β C Z κ (scale j) → v.PrefixShifted p z c k i r y L σ w

theorem PrefixShifts.shifted (h : v.PrefixShifts p z c k i r y L σ d)
    (hw : ShiftPrice β C Z θ₁ (scale j)) : v.PrefixShifted p z c k i r y L σ d :=
  h hw

end Gauge
end Critical.Shield.Method.Vary
