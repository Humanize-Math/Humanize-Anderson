import Critical.TransitArcLegSingleBundle
import Critical.TransitArcMeanTerminal
import Critical.TransitArcMeanWindow
import Critical.TransitArcSpanContact

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanSingleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance arcMeanSingleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcMeanSingleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

theorem SingleBundle.mean
    (h : SingleBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ σ C α)
    (g : s.Shot y) (hx : ‖kinetic x‖ ≤ 1/32)
    (hf : Secure (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) (τ (-y)/(β/2)))
    (ha : LinearFlow.Meter.Safe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a (τ (-y)/(β/2)))
    (ht : τ (-y) ≤ 1) (hπ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1)
    (hn : N ≤ A) (hz : ‖a‖ ≤ 1/32) (hd : ‖kinetic x-a‖ ≤ (A^4)⁻¹)
    (e : MeanWindow (β/2) heatCost ξ δ C α N) (i j : Fin 4) :
    |LinearFlow.Meter.cosine (LinearFlow.Meter.mean ν₀ (LinearFlow.Meter.residual (s.gridPhase (s.grid.firstFace y) x) (τ (-y))
      (kinetic x) a)) i j| ≤ N^(-(2*δ))/4 := by
  obtain ⟨hw,hpay,κ,hk,hs,hflat⟩ := e
  have hp := RealAxis.HeatSymbol.time_pos (-y)
  have hu := Real.sqrt_pos.mpr hp
  have hv : ∀ z, Decay.Prepared ((s.gridPhase (s.grid.firstFace y) x).V z)
      (Real.sqrt (τ (-y))) heatCost := by
    intro z
    rw [h.home.gridPhase_eq]
    intro ψ k hψ hk
    exact h.home.prior_prepared g.bound g.arc hu (Real.sq_sqrt hp.le).symm z hψ hk
  have h₀ : CloseColumn s (s.grid.firstFace y) x h.ht hf.small ha.origin.small N ξ C α :=
    hw.column hu (Real.sqrt_le_one.mpr ht) hπ (Real.sq_sqrt hp.le)
      h.home.cube (h.home.principal_gridPhase _) hv hf ha.origin hx
      (fun {_} g => h.home.reaction_strong g)
      (h.home.switchedReader g.bound hf hf.small).strong (h.initial hf.small)
  obtain ⟨_,_,_,_,_,_,_,href,hscale⟩ := hw
  obtain ⟨p⟩ := Seed.cover hu
  have h₁ := CloseColumn.twins (L₀:=0) h.home g.bound hx ha.origin hz h₀ ht hπ hv href
    (by linarith only [hscale.base,hscale.positive]) (by linarith only [hscale.cost]) hn hs p
  have h₂ := h₁.plain.rows (h.home.switchedReader g.bound ha.origin hf.small)
  have h₃ : LinearFlow.Meter.Frame (s.gridPhase (s.grid.firstFace y) x) (kinetic x) := by
    rw [h.home.gridPhase_eq]
    exact (g.mode_frame h.home).2.1
  have hN := zero_lt_one.trans_le hscale.large
  exact (ha.origin.mean_terminal h₃ hf.small ht h.ht hk hN (by unfold legLimit; positivity)
    le_rfl hflat h₂ i j).trans (hpay hn (norm_nonneg _) hd)

end Room
end Gauge
end Critical.Shield.Method.Vary
