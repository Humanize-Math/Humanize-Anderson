import Critical.TransitArcCellReplay
import Critical.AlarmTiltRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellDeckInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


local notation "Z₀" => Tape 0

namespace Room
variable {s} (h : s.Room (-N,x,0))

def firstDeck : (ℕ → Ω) → Z₀ := m.restoredTape W φ h.data.i s.grid 0

theorem firstDeck_meas : Measurable h.firstDeck :=
  m.restoredTape_meas W φ h.data.i s.grid 0

theorem firstDeck_split (hd : max φ.radius 2 ≤ D') :
    SeparateTape P₀ h.firstDeck (D' * Real.exp (-N)) := by
  have hj : 0 < s.grid.k := Tilt.grid_pos (s.start 0) s.grid
  refine fun {_ _ _} hr => Outer.Residual.separate φ W h.data.i m s.grid hj ?_ hr
  have hw := Real.exp_pos (-N)
  have he : s.grid.t (0+1) ≤ 2^2*(Real.exp (-N))^2 :=
    (s.grid.drift _ hj).2.trans (mul_le_mul (by linarith only [q.setup.small]) s.first_time
      (s.grid.pos 0).le (by norm_num))
  have hs : Real.sqrt (s.grid.t (0+1)) ≤ 2 * Real.exp (-N) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow]; exact he⟩
  apply max_le
  · rw [mul_comm,h.epsilon]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hd) hw.le
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) m.d.small).trans
    (hs.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hd) hw.le))

theorem firstDeck_value (a : Coordinates.Kinetic) (z : ℕ → Ω) :
    (s.gridPhase 0 x).V z = (h.play 0 0).V (h.firstDeck z) ∧
    Meter.reaction (s.gridPhase 0 x) (s.grid.t 0) a z =
      Meter.reaction (h.play 0 0) (s.grid.t 0) a (h.firstDeck z) := by
  rw [h.gridPhase_eq]
  refine ⟨rfl,?_⟩
  have he : (restrictSample (restore_measurable W) (h.stage 0)).A z =
      (h.play 0 0).A (h.firstDeck z) := (h.play_eq 0 (restore W z)).symm
  rw [Meter.reaction,Meter.reaction,he]

theorem firstDeck_entry (a : Coordinates.Kinetic) (z : ℕ → Ω) :
    s.firstOp a x z = cellForm (h.play 0 0).V
      (Meter.reaction (h.play 0 0) (s.grid.t 0) a) (h.play 0 0).V (h.firstDeck z) := by
  rw [firstOp,cellForm]
  simp only [(h.firstDeck_value a z).1,(h.firstDeck_value a z).2]

theorem firstDeck_principal : (h.play 0 0).ref.D = (matrixKinetic h.data.G h.cube).D := by
  rw [play,base_ref]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
