import Critical.TangentSweepTime
import Critical.TangentDuoCrudeStart
import Critical.AnnulusFreeCrudeSandwich
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepGlobalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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

local instance sweepGlobalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepGlobalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


open Shot.Sparse

set_option maxHeartbeats 450000

def sweepRoughFee (q : Plan β) (B A S : ℝ) :=
  (Reading.pulseCost * (⌊A⌋₊:ℝ)^2/S)^2 * ((4/β^2) * (8*(β+1))) *
    (|Room.crudeReserve q B| *Real.exp (2*A)+1)

theorem sweep_kernel {t : ℝ} (ht : 0 < Shot.Sparse.fineTime A t) (hu : Shot.Sparse.fineTime A t ≤ 1)
    (T : Op) (p : PT) :
    ‖physicalHeatSmoothedKernel ht T p‖ ≤
      (Reading.pulseCost*(⌊A⌋₊:ℝ)^2/radiusTime t)^2*‖T‖ := by
  have hn : (⌊A⌋₊:ℝ) ≠ 0 := by
    intro he
    rw [Shot.Sparse.fineTime,he] at ht
    norm_num at ht
  have hv (x : UnitTorus) : ‖physicalHeatVector ht x‖ ≤
      Reading.pulseCost*(⌊A⌋₊:ℝ)^2/radiusTime t := by
    refine (exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht hu x).trans_eq ?_
    unfold Reading.pulseCost Shot.Sparse.fineTime radiusTime
    rw [two_mul t,Real.exp_add]
    field_simp
    ring
  rw [physicalHeatSmoothedKernel]
  refine (norm_inner_le_norm _ _).trans ?_
  exact (mul_le_mul (hv p.1) ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hv p.2) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hv p.1))).trans_eq (by ring)

theorem sweep_global (hs : d.Scalable X H c) (hk : k ≤ endIndex) (ha : 40000 ≤ A)
    (p : PT) :
    Capped ν₀ 128 (fun z =>
      physicalHeatSmoothedKernel (fineTime_pos s (rtime k)) (d.current hk hk X z) p)
      (sweepRoughFee q B A (d.site hk).S * (4*Real.exp (c*A)*H)) := by
  let a := d.site hk
  let v := forward (r₀) w.2.1.2.1 X
  have hβ := q.beta
  have hp := s.scheduled d.fit d.small hk
  have hu : a.S ≤ 1 := (h₀).observation_time hp.bound hp.arc
  have ht : Shot.Sparse.fineTime A (rtime k) ≤ 1 :=
    (fineTime_le hp (h₀) ha).trans (by change a.S/16 ≤ 1;linarith only [hu])
  have he : radiusTime (rtime k) = a.S := by
    rw [show a.S = (rad k)^2 from d.site_time hk,radiusTime,Real.exp_log (d.fit.pos hk)]
  have hv : ‖v.2.1‖ ≤ Real.exp (c*A)*H :=
    (norm_fst_le v.2).trans ((norm_snd_le v).trans hs.1)
  have hr := (Room.crude_reserve s).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  obtain ⟨Y,hY,hy⟩ := hs.old_charge hk
  let Z := Real.exp (c*A)*H
  have hz : 0 ≤ Z := (norm_nonneg _).trans hs.1
  have hw : Bound ν₀ 128 (fun z => Z+Y z) (4*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=Z) (Real.norm_of_nonneg hz).le).add hY (by decide)).mono
      (by unfold Z;linarith)
  have hL : 0 ≤ sweepRoughFee q B A a.S := by unfold sweepRoughFee; positivity
  refine hw.capped.weighted hL ?_
  filter_upwards [hy] with z hY'
  have hD : ‖d.force hk hk X z‖ ≤ Y z :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hY'
  have hV : s.reserve*‖v.2.1‖ + ‖d.force hk hk X z‖ ≤
      (|Room.crudeReserve q B| *Real.exp (2*A)+1)*(Z+Y z) := by
    have hZ := (norm_nonneg _).trans hD
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul hr (hv.trans (le_add_of_nonneg_right hZ))
      (norm_nonneg _) (by positivity)) (hD.trans (le_add_of_nonneg_left hz))
  have hh := s.sandwich_size a z hu
    ((s.grid.first _ hp.bound).trans (s.grid.onArc hp.bound hp.arc).before)
    ((h₀).bounded hp.bound (restore W z)) v.2.1 (d.force hk hk X z)
  rw [Real.norm_of_nonneg (add_nonneg hz ((norm_nonneg _).trans hD))]
  refine (sweep_kernel (fineTime_pos s (rtime k)) ht (d.current hk hk X z) p).trans ?_
  rw [he,d.current_eq]
  have hT := hh.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  rw [sweepRoughFee,mul_assoc _ (|Room.crudeReserve q B| *Real.exp (2*A)+1),
    mul_assoc _ ((4/β^2) * (8*(β+1)))]
  exact mul_le_mul_of_nonneg_left hT (sq_nonneg _)

end Board
end Gauge
end Critical.Shield.Method.Vary
