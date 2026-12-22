import Critical.TransitArcShiftedCode
import Critical.TransitArcShiftedMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShiftPackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁} {b f : ℝ → Modes.Sample (ℕ → Ω)}

def deskSlope (n : ℕ) (a L : Coordinates.Kinetic) (u : ℝ)
    (i : Fin (s.grid.tiles n).n) (z : Tape₀ n) :=
  u⁻¹*(h'.deskRead n (a+u • L) i z - h.deskRead n a i z)

def deskIncrement (n : ℕ) (a L : Coordinates.Kinetic) (u : ℝ)
    (i : Fin (s.grid.tiles n).n) (z : Tape₀ n) :=
  u⁻¹*(h'.deskJump n (a+u • L) i z - h.deskJump n a i z)

structure CellBounds {ρ : ℝ} (p : Cover ρ) (C Z θ N : ℝ)
    (X : Fin p.n → Tape₀ n → ℝ) : Prop where
  bound : ∀ i z, |X i z| ≤ Real.exp (C*N)
  decay : ∀ i R, Z*N*ρ/8 ≤ R → ∀ u v : Tape₀ n,
    (∀ l, ∀ x ∈ testing R (p.center i), (u l x).re = (v l x).re) →
    |X i u-X i v| ≤ Real.exp (C*N)*Real.exp (-θ*(R/ρ))

theorem desk_measures (hn : n < s.grid.k) (hx : ‖kinetic x‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/1024) (i : Fin (s.grid.tiles n).n) :
    Measurable (h.deskRead n a i) ∧ Measurable (h.deskJump n a i) := by
  have h₀ := h.desk_safe hn (Or.inl rfl) hx ha
  have h₁ := h.desk_safe hn (Or.inr rfl) hx ha
  refine ⟨read_measurable _ h₀ i,?_⟩
  unfold deskJump
  exact tile_measurable _ h₀ h₁ i

theorem desk_lifts (hn : n < s.grid.k)
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024)
    (hx' : ‖kinetic x'‖ ≤ β/1024) (ha' : ‖a+u • L‖ ≤ β/1024)
    (hb : b r = s.gridPhase n x) (hf : f r = s.gridPhase (n+1) x)
    (hb' : b (shiftBy r σ u) = s.gridPhase n x') (hf' : f (shiftBy r σ u) = s.gridPhase (n+1) x')
    (hp : 8*m.padding φ h.data.i s.grid n ≤ Z*N*Real.sqrt (s.grid.t (n+1)))
    (h₁ : CellBounds (s.grid.tiles n) C Z θ₁ N (h.deskSlope h' n a L u))
    (h₂ : CellBounds (s.grid.tiles n) C Z θ₁ N (h.deskIncrement h' n a L u)) :
    let c := s.grid.tiles n
    let t := s.grid.t (n+1)
    let w := s.dropBudget d n hn
    Nonempty (GridDrop.Lifted w W φ m h.data.i s.grid n c (cellSlope c b r t a L σ u)) ∧
    Nonempty (GridDrop.Lifted w W φ m h.data.i s.grid n c (insertionSlope c b f r t a L σ u)) := by
  refine ⟨⟨⟨hn,hp,h.deskSlope h' n a L u,?_,?_,h₁.bound,h₁.decay⟩⟩,
    ⟨⟨hn,hp,h.deskIncrement h' n a L u,?_,?_,h₂.bound,h₂.decay⟩⟩⟩
  · intro i z
    rw [cellSlope,hb,hb',h.desk_value,h'.desk_value,h'.desk_same h,deskSlope]
  · intro i
    exact measurable_const.mul (((h'.desk_measures hn hx' ha' i).1).sub
      (h.desk_measures hn hx ha i).1)
  · intro i z
    rw [insertionSlope,h.desk_change hb hf,h'.desk_change hb' hf',h'.desk_same h,deskIncrement]
  intro i
  exact measurable_const.mul (((h'.desk_measures hn hx' ha' i).2).sub
    (h.desk_measures hn hx ha i).2)

end Room
end Gauge
end Critical.Shield.Method.Vary
