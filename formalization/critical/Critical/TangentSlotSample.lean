import Critical.TangentSlotReport
import Critical.TangentThermalPresamples
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSampleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotSampleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSampleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)

theorem sample_reach (hs : d.DecisionSignals) (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe i →
      Room.Reach s i (d.frozenState hk X z i) := by
  filter_upwards [(h₀).reach_jet d.room (passing w A (r₀) X) hi,
    (h₀).reach_noise (π₀) hi] with z hz hn hu
  have hh := hk
  rw [show d.frozenState hh X z i = (h₀).jet (passing w A (r₀) X) s.surface i z +
    (h₀).jointRate (π₀) i z ((d.motion hh X).perturb.average volume z) from hs.state hi.le hh X z]
  intro x y r f g hf hg he
  rw [ContinuousLinearMap.add_apply,inner_add_left,hz hu hf hg he,hn _ hf hg he,add_zero]


theorem sample_represent (hs : d.DecisionSignals) (hk : k ≤ endIndex) (t : PT) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ℓ₀) →
    d.sampleEntry hk X t z = ((-(σ₀):ℝ):ℂ) *
      Reading.report (d.site hk).positive (Shot.sandwich (d.site hk) z (v₀).2.1
        (d.frozenState hk X z (ℓ₀))) t := by
  let c := scaling w A (r₀) X
  have hc : c ≠ 0 := (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne'
  have hv : (-c) • (v₀) = forward (r₀) w.2.1.2.1 X := by
    unfold passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc,one_smul]
  have hi : level s N θ k ≤ s.grid.k := (s.scheduled d.fit d.small hk).bound
  have hh := (ae_restrict_iff' ((h₀).safe_meas hi)).mp (d.force_eq hk hk X)
  filter_upwards [hh] with z hz h
  change Reading.report (d.site hk).positive (d.current hk hk X z) t = _
  rw [current_eq,hz h,hs.state hi hk X z,←hv]
  exact report_scale (d.site hk) z (-c) (v₀).2.1 (d.state hk X z (ℓ₀)) t.1 t.2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem scheduled_radius (g : Regime C N θ) (hk : k ≤ endIndex) :
    (ℓ₀) < s.grid.k ∧ (rad k) ≤ (t₀) ∧ (t₀) ≤ 2*(rad k) := by
  have hi : (ℓ₀) < s.grid.k := (d.level_le le_rfl hk g).trans_lt d.last_interior
  have h := (s.scheduled d.fit d.small hk).arc
  have hu := h.2
  rw [Mesh.logPoint,min_eq_left hi] at hu
  have hp := d.fit.pos hk
  refine ⟨hi,(Real.log_le_log_iff hp (Real.sqrt_pos.mpr (s.grid.pos _))).mp hu,?_⟩
  have hw := (s.grid.onArc hi.le h).before
  change s.grid.t (ℓ₀) ≤ RealAxis.HeatSymbol.time (-(Real.log (rad k))) at hw
  rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log hp] at hw
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (s.grid.step _ hi).2.trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hw (s.grid.pos _).le (by norm_num)

end Board
end Gauge
end Critical.Shield.Method.Vary
