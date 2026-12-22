import Critical.TransitArcLegTiltColumn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legTiltMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance legTiltMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legTiltMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall LinearFlow.Meter.Trace.Growth
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


def CloseMotion {h : s.Room (-A,x,0)} (d : h.RawMotion j Γ I)
    (hr : 0 < t/512) (a : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator)
    (σ N ξ C α : ℝ) : Prop :=
  ∀ u ∈ Ioo (0:ℝ) 1, TailKernel W hr
    (LinearFlow.Meter.moved (s.gridPhase j x) t a (d.marked t a Y) (line a u))
    (Real.sqrt t) (t^2*σ) N A (ξ/2) C α

theorem CloseMotion.twins {h : s.Room (-A,x,0)} {d : h.RawMotion j Γ I}
    (e : CloseMotion d hr a Y σ N ξ C α) (hj : j ≤ s.grid.k) (hwin : SourceWindow s)
    (ha : LinearFlow.Meter.Safe (s.gridPhase j x) t a K) (q₀ : KernelReader W Y)
    (hz : ‖a‖ ≤ 1/32) (ht : t ≤ 1) (hπ : 2*Real.pi*Real.sqrt t ≤ 1)
    (hs : 0 ≤ σ) (hw : StripWindow C α ξ κ N) (p : Seed.Cover (Real.sqrt t)) :
    TwinMotion d p hr a Y σ (legLimit ξ N) (legLimit ξ N) κ := by
  have hp := ha.origin.positive
  have hm := zero_le_one.trans hwin.1
  constructor
  · intro u hu
    exact hw.plain (Real.sqrt_pos.mpr hp) hm (by positivity) (e u hu) p
  intro u hu
  obtain ⟨c,hc₀,⟨r⟩,hh⟩ := d.source_reads hwin.1 hj (hwin.2 h _ hj) (h.phase_potential j)
  have heq : c.corrected (s.gridPhase j x) t a Y = d.marked t a Y := by
    rw [Shot.Source.corrected,hc₀]
    rfl
  have hf := Ioo_subset_Icc_self hu
  obtain ⟨reader⟩ := r.marked_reader hh q₀ (h.kernelReader hj ha.origin) ha.origin
    (h.kernelReader hj (ha u hf)) (ha u hf)
  rw [heq] at reader
  have hg : ‖line a u‖ ≤ 1/32 := by
    rw [line,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hf.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hf.1)).trans hz
  exact hw.marked hp ht hπ hm reader.strong hg (-a) hs (e u hu) p

end Room
end Gauge
end Critical.Shield.Method.Vary
