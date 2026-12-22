import Critical.TransitArcPinReady
import Critical.TransitArcShapeTable
import Critical.TangentStartTape
import Critical.TransitArcClockAngular

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPinAllowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time

def PinAllowance (β A : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] 
    {G : KineticMatrix} (hG : matrixCube G (1/8)) {d : Modes.Sample Ω}
    {t : ℝ} {a : Coordinates.Kinetic}, d.ref.D = (matrixKinetic G hG).D →
    (∀ z, Decay.Prepared (d.V z) (Real.sqrt t) heatCost) →
    Meter.Safe d t a (t/(β/2)) → t ≤ 1 → 2*Real.pi*Real.sqrt t ≤ 1 →
    Meter.PinReady d t a (t/(β/2)) A

theorem pin_allowance (hb : 0 < β) : ∃ A : ℝ, 0 ≤ A ∧ PinAllowance β A := by
  obtain ⟨C,κ,hC,hκ,h⟩ := Meter.replay_rapid (half_pos hb)
    (show 0 ≤ heatCost by unfold heatCost; positivity)
  let A := Meter.pinPrice (C*Real.exp (8*κ)*Outer.Modulation.shellFactor κ)
  refine ⟨max 65536 A,le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro Ω _ G hG d t a hD hv hs ht hπ
  have hw := hs.origin.positive
  refine Meter.pin_ready hs ht hC hκ ?_
  intro u hu z
  exact h (Real.sqrt_pos.mpr hw) (Real.sqrt_le_one.mpr ht) hπ
    (Real.sq_sqrt hw.le).symm.le hG z hD (fun {_ _} hf => hv z hf) (hs _ hu)


structure PinWindow (β N M ξ : ℝ) : Prop where
  allowance : PinAllowance β (N^ξ)
  frequency : 2*Real.pi ≤ β*M

theorem pin_windows (hb : 0 < β) (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, ∀ N : ℝ, scale j ≤ 2*N → PinWindow β N (scale j) ξ := by
  obtain ⟨A,_,ha⟩ := pin_allowance hb
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hξ).eventually
    (eventually_ge_atTop A))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*n)),
    (scale_tendsto.const_mul_atTop hb).eventually (eventually_ge_atTop (2*Real.pi))]
    with j hj hπ N hm
  refine ⟨?_,hπ⟩
  intro Ω _ G hG d t a hD hv hs ht hp
  exact (ha hG hD hv hs ht hp).increase (hn N (by linarith only [hj,hm]))

end Gauge
end Critical.Shield.Method.Vary
