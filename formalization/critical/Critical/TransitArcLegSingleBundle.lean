import Critical.TransitArcLegTiltBundle
import Critical.TransitArcLegOuterWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legSingleBundleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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
local instance legSingleBundleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legSingleBundleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

structure SingleBundle (s : Gauge W φ m B A) (j : ℕ) (x : State)
    (t : ℝ) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) (N ξ σ C α : ℝ) where
  Γ : Type
  I : Type
  [meas : MeasurableSpace Γ]
  home : s.Room (-A,x,0)
  d : home.RawMotion j Γ I
  ht : 0 < t/512
  initial : ∀ hx : ‖kinetic x‖ ≤ 1/8,
    SingleColumn W ht (centeredColumn (s.gridPhase j x) t (kinetic x) hx)
      (Real.sqrt t) (t*(Real.sqrt N)⁻¹) N ξ C α
  response : CloseMotion d ht a Y σ N ξ C α

attribute [local instance] SingleBundle.meas

def SingleBundle.close
    (h : SingleBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ σ C α)
    (g : s.Shot y) (hx : ‖kinetic x‖ ≤ 1/32)
    (hf : Secure (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) (τ (-y)/(β/2)))
    (ha : LinearFlow.Meter.Safe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a (τ (-y)/(β/2)))
    (ht : τ (-y) ≤ 1) (hπ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1)
    (e : OuterWindow (β/2) heatCost C α ξ N) :
    CloseBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ σ C α := by
  have hp := RealAxis.HeatSymbol.time_pos (-y)
  have hu := Real.sqrt_pos.mpr hp
  have hv : ∀ z, Decay.Prepared ((s.gridPhase (s.grid.firstFace y) x).V z)
      (Real.sqrt (τ (-y))) heatCost := by
    intro z
    rw [h.home.gridPhase_eq]
    intro ψ k hψ hk
    exact h.home.prior_prepared g.bound g.arc hu (Real.sq_sqrt hp.le).symm z hψ hk
  have H {b : Coordinates.Kinetic}
      (hb : Secure (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) b (τ (-y)/(β/2))) :
      CloseColumn s (s.grid.firstFace y) x h.ht hf.small hb.small N ξ C α :=
    e.column hu (Real.sqrt_le_one.mpr ht) hπ (Real.sq_sqrt hp.le)
      h.home.cube (h.home.principal_gridPhase _) hv hf hb hx
      (fun {_} g => h.home.reaction_strong g)
      (h.home.switchedReader g.bound hf hf.small).strong (h.initial hf.small)
  exact ⟨h.Γ,h.I,h.home,h.d,kinetic x,hf.small,hx,h.ht,fun _ => H ha.origin,
    fun u hu _ => H (ha u (Ioo_subset_Icc_self hu)),h.response⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
