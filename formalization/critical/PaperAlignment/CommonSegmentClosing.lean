import PaperAlignment.CommonSegmentBalance
import PaperAlignment.CommonSegmentFinalBox
import PaperAlignment.CommonSegmentTerminal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentClosingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonSegmentClosingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonSegmentClosingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time


open Coordinates


variable {δ : ℝ}



theorem segment_closing (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hξ : 0 < ξ)
    (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2) :
    ∀ᶠ N : ℝ in atTop, ∀ {A y α β₀ C Z D₀ H : ℝ} {s : Gauge W φ m B A} {x : State}
    {a m₀ L₀ : Coordinates.Kinetic} {Y : (ℕ → Ω) → Operator}
    (h : OrbitBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ (Z/N) C α)
    (_ : s.Shot y) (_ : ‖kinetic x‖ ≤ 1/32)
    (_ : Secure (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) (τ (-y)/(β/2)))
    (_ : LinearFlow.Meter.SegmentSafe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a m₀ (τ (-y)/(β/2)))
    (_ : ‖a‖ ≤ 1/32) (_ : ‖m₀‖ ≤ 1/32)
    (_ : τ (-y) ≤ 1) (_ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1)
    (_ : N ≤ A) (_ : 0 < Z)
    (_ : MeanWindow (β/2) heatCost ξ δ C α N) (_ : KernelReader W Y)
    (_ : ReferenceWindow (β/2) heatCost β₀ N) (_ : α ≤ β₀) (_ : 1 ≤ C)
    (_ : MotionReady W φ m B ξ C α N)
    (_ : -A ≤ y) (_ : y < -β*A)
    (_ : ∀ hv : ‖kinetic x‖ ≤ 1/8,
      SingleColumn W h.ht (centeredColumn (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) hv)
      (Real.sqrt (τ (-y))) (τ (-y)*(Real.sqrt N)⁻¹) N ξ C α)
    (_ : ‖kinetic x-a‖ ≤ (A^4)⁻¹) (_ : Mark Y)
    (_ : SignalWindow (β/2) heatCost α ξ δ N)
    (_ : PlainBalance (s.gridPhase (s.grid.firstFace y) x) P (τ (-y)) a (kinetic x)
      Y L₀ (Z/N) (N^(-(2*δ))))
    (_ : ‖L₀‖ ≤ 1) (_ : ‖L₀‖ ≤ H) (_ : ‖a‖+N^(-(2*δ)) ≤ LinearFlow.Meter.radius)
    (_ : N*primary ν₀ (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a ∈ Icc (1/D₀) D₀)
    (_ : N*primary ν₀ (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a ≤ 256/β)
    (_ : |N*LinearFlow.Meter.velocity ν₀ (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a L₀ Y (Z/N)| ≤ H),
    let U₀ := s.gridPhase (s.grid.firstFace y) x
    SegmentBandBounds ν₀ U₀ (τ (-y)) a m₀ Y N (N^ξ) (N^(2*ξ)*(Z/N)) ∧
    LinearFlow.Meter.Finish ν₀ U₀ (τ (-y)) a L₀ Y Z N D₀ (N^(-(2*δ))) H := by
  filter_upwards [eventually_gt_atTop (0:ℝ),segment_terminal W φ m B hξ,
    (tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop (lowPrice β)),
    end_leg_window q.beta hd hx] with N hN hterm hsmall hlegs
  intro A y α β₀ C Z D₀ H s x a m₀ L₀ Y h g hx href₀ ha ha₀ hm₀ ht hπ hn hz e q₀ href hk hc
    w hl hy hcol hnear hp hsig hbal hL hH hwidth hmodel hpri hvel U₀
  have hs := div_pos hz hN
  obtain ⟨_,_,ho,hbands,he⟩ := hterm (L₀ := L₀) h g hx href₀ ha ha₀ hm₀ ht hπ hn hs e q₀
    href hk hc w hl hy hcol hnear hp
  rw [max_eq_left hsmall] at hbands
  have hmarked := h.segment_mark hn hπ g hl hy hs.le href₀ ha.origin q₀ hx ha₀ hnear hN hsig hbal
  exact ⟨hbands,ha.origin.segment_finish q.beta hN ht hL hH hlegs hpri hmodel hwidth
    (Real.rpow_nonneg hN.le _) hvel ho hmarked he⟩

#print axioms segment_closing
end Room
end Gauge
end Critical.Shield.Method.Vary
