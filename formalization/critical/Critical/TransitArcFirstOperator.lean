import Critical.TransitArcEntryPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcQuadraticInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def firstOp (a : Coordinates.Kinetic) (x : State) (z : ℕ → Ω) : Op :=
  let d := s.gridPhase 0 x
  ContinuousLinearMap.adjoint (d.V z) * (Meter.reaction d (s.grid.t 0) a z * d.V z)

def firstJet (a L : Coordinates.Kinetic) (x : State) (z : ℕ → Ω) : Op :=
  let d := s.gridPhase 0 x
  let V := Meter.reaction d (s.grid.t 0) a z * d.V z
  ContinuousLinearMap.adjoint V * (Meter.screenJet (s.grid.t 0) a L * V)

theorem first_entry (a : Coordinates.Kinetic) (x : State) (z : ℕ → Ω) :
    s.firstSquare a x z = (localEntry (s.firstOp a x) unitVector unitVector z).re := by
  simp only [firstSquare,Meter.quadratic,localEntry,firstOp,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem first_vector (hf : Meter.Frame (s.gridPhase 0 x) (kinetic x))
    (h : Meter.Secure (s.gridPhase 0 x) (s.grid.t 0) a Hs) (z : ℕ → Ω) :
    let d := s.gridPhase 0 x
    Meter.vector d (s.grid.t 0) a 0 z =
      -(Meter.reaction d (s.grid.t 0) a z (d.V z unitVector)) := by
  have he := h.solve_wave hf 0 z
  simp only [LinearFlow.Meter.source,Meter.symbol_zero,Complex.ofReal_zero,zero_smul,add_zero] at he
  unfold Meter.vector Meter.displacement
  exact sub_eq_iff_eq_add.mpr (by rw [neg_add_eq_sub]; exact eq_sub_iff_add_eq.mpr he)

theorem first_jet_entry (hf : Meter.Frame (s.gridPhase 0 x) (kinetic x))
    (h : Meter.Secure (s.gridPhase 0 x) (s.grid.t 0) a Hs) (L : Coordinates.Kinetic) (z : ℕ → Ω) :
    Meter.jetEnergy (s.gridPhase 0 x) (s.grid.t 0) a L z =
      (localEntry (s.firstJet a L x) unitVector unitVector z).re := by
  simp only [Meter.jetEnergy,Meter.quadratic,s.first_vector hf h z,localEntry,firstJet,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,map_neg,
    inner_neg_left,inner_neg_right,neg_neg]

def firstSecant (a L : Coordinates.Kinetic) (b : ℝ → State) (σ r u : ℝ) (z : ℕ → Ω) : Op :=
  ((σ⁻¹*(u-r)⁻¹ : ℝ) : ℂ) • (s.firstOp a (b u) z - s.firstOp a (b r) z) -
    s.firstJet a L (b r) z

theorem first_secant_entry (hf : Meter.Frame (s.gridPhase 0 (b r)) (kinetic (b r)))
    (h : Meter.Secure (s.gridPhase 0 (b r)) (s.grid.t 0) a Hs)
    (L : Coordinates.Kinetic) (σ u : ℝ) (z : ℕ → Ω) :
    (localEntry (s.firstSecant a L b σ r u) unitVector unitVector z).re =
      σ⁻¹ * slope (fun t => s.firstSquare a (b t) z) r u -
        Meter.jetEnergy (s.gridPhase 0 (b r)) (s.grid.t 0) a L z := by
  rw [s.first_jet_entry hf h L z,slope_def_field,s.first_entry,s.first_entry]
  simp only [localEntry,firstSecant,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_sub_right,inner_smul_right,
    Complex.sub_re,Complex.re_ofReal_mul]
  ring

end Gauge
end Critical.Shield.Method.Vary
