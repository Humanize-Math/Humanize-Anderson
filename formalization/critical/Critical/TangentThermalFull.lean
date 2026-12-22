import Critical.TangentThermalBasis
import Critical.TangentThermalKeep
import Critical.TangentThermalJoins
import Critical.TangentThermalUnit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator
variable {d} {c γ : ℝ} {i l : ℕ}

/-- The unclipped Gaussian part of a compensated tangent is present even
when the physical tangent is set to zero. This lemma pays for that part
at a scale small enough for all the local approximation errors. -/
theorem Scalable.rejected (h : d.Scalable X H (2*historyExponent m+60))
    (hi : i ≤ endIndex) (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hr : ReadySwitch s)
    (hb : 128*64*exists_physicalHeatVector_norm_le_inverse.choose/β ≤ Real.exp A)
    (hH : 0 ≤ H) (p : Ends)
    (he : (ν₀).real ((h₀).safe l)ᶜ ≤ Real.exp (-(32*(historyExponent m+512))*A)) :
    let a := (h₀).contact hl ht
    let r := d.motion hi X
    let b := Shot.factor A (r₀) w.2.1.2.1 X
    let v := forward (r₀) w.2.1.2.1 X
    let Y := Shot.keptMark a ((h₀).safe l) (fun z => (h₀).tangentJet l z v)
      (r.response l) v.2.1 b p
    let Z := (h₀).adjustedForm (r.response l) b hl ht v
    Capped ν₀ 8 ((Z (Cubic.Warm.sample p)).tangent - Y) (Real.exp (-320*A)*H) := by
  intro a r b v Y Z
  have hh : a.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-t))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 (h₀) hl ht).start
  have hu := Shot.marked_vector a ((h₀).observation_time hl ht) q.beta hh hb
  obtain ⟨f,hf,hy⟩ := h.2.2 hi l hl
  have hz := (hf.shorten (by decide : 8 ≤ 128) (by decide) ((h₀).safe l)ᶜ).indicator
    ((h₀).safe_meas hl).compl
  have hc := exclusion_charge (historyExponent_nonneg m) s.pos.le measureReal_nonneg he hH
  unfold Z Room.adjustedForm Y
  rw [Shot.rejected_mark]
  refine Capped.mono (hz.capped.weighted (by positivity : 0 ≤ Real.exp A^14) ?_) hc
  filter_upwards [hy] with z h'
  by_cases hv : z ∈ ((h₀).safe l)ᶜ
  · rw [Set.indicator_of_mem hv,Set.indicator_of_mem hv,Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    have h₁ : ‖b • r.response l z‖ ≤ |f z| := h'.trans (le_abs_self _)
    refine (mul_le_mul (hu z p.1) (((b • r.response l z) : Op).le_opNorm _ |>.trans
      (mul_le_mul h₁ (hu z p.2) (norm_nonneg _) (abs_nonneg _))) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  · rw [Set.indicator_of_not_mem hv,norm_zero,Set.indicator_of_not_mem hv,norm_zero,mul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
