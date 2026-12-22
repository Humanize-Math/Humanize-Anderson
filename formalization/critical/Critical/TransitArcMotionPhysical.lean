import Critical.TransitArcMotionReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMotionPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance arcMotionPhysicalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcMotionPhysicalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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



def PhysicalMotion {h : s.Room (-A,x,0)} (d : h.RawMotion j Γ I)
    (hr : 0 < t/512) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator)
    (σ N ξ C α : ℝ) : Prop :=
  BaseMotion W hr (LinearFlow.Meter.moved (s.gridPhase j x) t a (d.marked t a Y) (kinetic x))
    (Real.sqrt t) (t^2*σ) N ξ C α

theorem PhysicalMotion.close {h : s.Room (-A,x,0)} {d : h.RawMotion (s.grid.firstFace y) Γ I}
    {hr : 0 < τ (-y)/512} (e : PhysicalMotion d hr a Y σ N ξ C α)
    (w : MotionReady W φ m B ξ C α N) (hn : N ≤ A)
    (p : s.Shot y) (hl : -A ≤ y) (hy : y < -β*A) (hs : 0 ≤ σ)
    (hf : Secure (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) (kinetic x) (τ (-y)/(β/2)))
    (ha : LinearFlow.Meter.Safe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a (τ (-y)/(β/2)))
    (q₀ : KernelReader W Y) :
    CloseMotion d hr a Y σ N ξ C α := by
  obtain ⟨hwin,hπ,L,H,c,hH,hbudget,hstable⟩ := w hn h p hl hy hr
  have hp := RealAxis.HeatSymbol.time_pos (-y)
  have hw := Real.sqrt_pos.mpr hp
  have ht : τ (-y) ≤ 1 := by
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (hy.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)))
  have hv : ∀ z, Decay.Prepared ((s.gridPhase (s.grid.firstFace y) x).V z)
      (Real.sqrt (τ (-y))) heatCost := by
    intro z
    rw [h.gridPhase_eq]
    intro ψ k hψ hk
    exact h.prior_prepared p.bound p.arc hw (Real.sq_sqrt hp.le).symm z hψ hk
  obtain ⟨d₀,he,⟨r⟩,hh⟩ := d.source_reads hwin.1 p.bound (hwin.2 h _ p.bound) (h.phase_potential _)
  have heq : d₀.corrected (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a Y =
      d.marked (τ (-y)) a Y := by
    rw [Shot.Source.corrected,he]
    rfl
  obtain ⟨reader⟩ := r.marked_reader hh q₀ (h.kernelReader p.bound ha.origin) ha.origin
    (h.kernelReader p.bound hf) hf
  rw [heq] at reader
  intro u hu
  exact hbudget.output hw (Real.sqrt_le_one.mpr ht) hπ (Real.sq_sqrt hp.le)
    h.cube (h.principal_gridPhase _) hv hf (ha u (Ioo_subset_Icc_self hu))
    (fun {_} g => h.reaction_strong g) reader.strong (by positivity) hn hH hstable e

end Room
end Gauge
end Critical.Shield.Method.Vary
