import Critical.TransitArcScalarJoin
import Critical.TransitArcPinAllowance
import Critical.TransitArcKernelResults
import Critical.TransitArcPinCombined
import Critical.SpatialRestartOrbitKernels

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitEndpointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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

namespace Room

variable (h : s.Room w)
local instance orbitEndpointSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitEndpointBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time


open Coordinates


variable {δ : ℝ}


local notation "α₀" => kinetic x
local notation "U₀" => s.gridPhase (s.grid.firstFace y) x

omit [Nonempty Ω] in
theorem OrbitBundle.endpoint
    (h : OrbitBundle s (s.grid.firstFace y) x (τ (-y)) (α₀) Y N ξ σ C α)
    (g : s.Shot y) (hx : ‖kinetic x‖ ≤ 1/32)
    (ha : LinearFlow.Meter.Safe (U₀) (τ (-y)) (α₀) (τ (-y)/(β/2)))
    (ht : τ (-y) ≤ 1) (hπ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1)
    (hn : N ≤ A) (he : 1 ≤ N) (hs : 0 < σ) (hξ : 0 < ξ)
    (e : MeanWindow (β/2) heatCost ξ δ C α N)
    (hread : KernelReader W Y) (hp : Mark Y)
    (href : ReferenceWindow (β/2) heatCost β₀ N) (hk : α ≤ β₀) (hc : 1 ≤ C)
    (w : MotionReady W φ m B ξ C α N) (hl : -A ≤ y) (hy : y < -β*A)
    (hcol : ∀ hv : ‖kinetic x‖ ≤ 1/8,
      SingleColumn W h.ht (centeredColumn (U₀) (τ (-y)) (α₀) hv)
      (Real.sqrt (τ (-y))) (τ (-y)*(Real.sqrt N)⁻¹) N ξ C α)
    (hpin : PinAllowance β (N^ξ)) (hshape : ShapeAllowance β (N^ξ)) :
    (∀ i j, |LinearFlow.Meter.cosine (LinearFlow.Meter.mean ν₀
      (ordinary (U₀) (τ (-y)) (α₀))) i j| ≤ N^(-(2*δ))/2) ∧
    BandBounds ν₀ (U₀) (τ (-y)) (α₀) Y N (max (N^ξ) (lowPrice β)) (N^(2*ξ)*σ) := by
  have hN := zero_lt_one.trans_le he
  obtain ⟨hmn,⟨k⟩⟩ := h.kernels g hx ha ht hπ hn hs.le e hread href hk hc w hl hy hcol
  refine ⟨hmn,?_⟩
  have hv : StronglyMeasurable (U₀).V := by
    rw [← h.home.phase_potential]
    exact s.potential_meas _ _
  have hu := RealAxis.HeatSymbol.time_pos (-y)
  have hy : ∀ z, Decay.Prepared ((U₀).V z) (Real.sqrt (τ (-y))) heatCost := by
    intro z
    rw [h.home.gridPhase_eq]
    intro ψ l hψ hl
    exact h.home.prior_prepared g.bound g.arc (Real.sqrt_pos.mpr hu) (Real.sq_sqrt hu.le).symm z hψ hl
  have hd := hpin h.home.cube (h.home.principal_gridPhase _) hy ha ht hπ
  have hk : PinBounds ν₀ (U₀) (τ (-y)) (α₀) Y N ξ σ :=
    Or.inr fun _ hu _ h ht hn hσ => k.charges hv h hu ht hσ hn
  have hg := hk.thin hd he hs hp hξ
  exact (hg.bands le_rfl (hshape h.home.cube (h.home.principal_gridPhase _) hy ha ht hπ)).bands
    ht ha q.beta hN

end Room
end Gauge
end Critical.Shield.Method.Vary
