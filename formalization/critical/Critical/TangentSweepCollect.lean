import Critical.TangentSweepCharge
import Critical.TangentSweepRestart
import Critical.TangentSlotPulseRotate
import Critical.TangentSlotCollector
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepCollectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance sweepCollectSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepCollectBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

set_option maxHeartbeats 420000

def sweepPrice (A S H : ℝ) (o : ℕ) :=
  (⌊A⌋₊:ℝ)^8*(A^(oldPower o)*H/S^3+strip 1 A*H/S^3)

theorem sweep_shift (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV)
    (a : Contact (ℕ → Ω) β) (u₀ c₀ : ℝ) (p : PT) :
    sweepChange a u₀ c₀ (d.force hi hi X) (d.force hk hk X) p =
      fun z => sweepChange a u₀ c₀ (d.force hi hi X) (d.supplied X hi (indices k)) p z +
      sweepChange a u₀ c₀ 0 (d.changeResponse X hi hk (indices k)) p z := by
  funext z
  have he : d.force hk hk X z - d.force hi hi X z =
      d.supplied X hi (indices k) z - d.force hi hi X z + d.changeResponse X hi hk (indices k) z := by
    unfold changeResponse
    rw [←d.updated_direction,d.supplied_level hk]
    abel
  simp only [sweepChange,he,ContinuousLinearMap.add_apply,inner_add_right,
    Pi.zero_apply,sub_zero]

def SweepChanges (hk : k ≤ endIndex) (X : TangentV) (o : ℕ) (H : ℝ) : Prop :=
  ∀ i, ∀ hi : i < k, k ≤ i+o → ∀ p : PT,
    let a := d.site hk
    let hκ := hi.le.trans hk
    Capped ((ν₀).restrict ((h₀).safe (indices k))) 128
      (sweepChange a (sweepLog A (rtime k)) (sweepBase A a)
        (d.force hκ hκ X) (d.force hk hk X) p)
      (strip 1 A*H/a.S^3)

theorem sweep_collect (h : Regime C N θ) (hk : k ≤ endIndex)
    (hN : 4 ≤ N) (hr : 2 ≤ θ*r) (hn : sweepLength n r ≤ k)
    (S : Set (ℕ → Ω)) (hS : MeasurableSet S) (hSi : S ⊆ (h₀).safe (indices k))
    (hz : ∀ z ∈ S, Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (indices k) n (historyWidth (sweepLength n r)) A)
    (hh : d.SweepCharges c) (hs : d.Scalable X H c) (hH : 0 ≤ H)
    (hd : ∀ i, ∀ hi : i < k, k ≤ i+sweepLength n r →
      d.charge (hi.le.trans hk) X ≤ A^(sweepLength n r+1)*H)
    (hu : d.SweepChanges hk X (sweepLength n r) H) (p : PT) :
    Capped ((ν₀).restrict S) 128 (fun z =>
      physicalHeatSmoothedKernel (fineTime_pos s (rtime k)) (d.current hk hk X z) p)
      (((k:ℝ)+1)*sweepPrice A (d.site hk).S H (sweepLength n r)) := by
  have hr₀ : r ≠ 0 := by intro h'; rw [h',Nat.cast_zero,mul_zero] at hr; norm_num at hr
  have ht := (d.site hk).positive
  have hκ : 0 ≤ strip 1 A := (Real.exp_pos _).le
  have ha := s.pos
  have hQ : 0 ≤ sweepPrice A (d.site hk).S H (sweepLength n r) := by
    unfold sweepPrice; positivity
  let F (i : Fin (k+1)) := {z | d.absent ((Nat.le_of_lt_succ i.isLt).trans hk)
    (indices k) (rtime k) p z}
  let Q (i : Fin (k+1)) := i.val+2*r ≤ k ∧ k ≤ i.val+sweepLength n r
  have hF (i : Fin (k+1)) : MeasurableSet (F i) :=
    d.absent_meas ((Nat.le_of_lt_succ i.isLt).trans hk) (indices k) (rtime k) p
  refine joined_over hS F Q hF hQ ?_ ?_
  · intro i hi
    have hc : i.val < k := by have := hi.1; omega
    let hκ := hc.le.trans hk
    have hν : (ν₀).restrict (S ∩ F i) ≤ (ν₀).restrict ((h₀).safe (indices k)) :=
      Measure.restrict_mono (inter_subset_left.trans hSi) le_rfl
    have hm := hh hs hH hk hκ h hr hi.1 hi.2 (hd _ hc hi.2) p hν
      ((ae_restrict_mem (hS.inter (hF i))).mono (fun z hz => hz.2))
    have hb := (hu i.val hc hi.2 p).mono_measure hν
    refine (hm.sub hb (by decide)).weighted (pow_nonneg (Nat.cast_nonneg _) 8) ?_
    exact .of_forall fun z => by
      rw [d.sweep_restart hk X hκ p z,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 8)]
  · intro z hzs
    obtain ⟨i,hi,hv,hw⟩ := d.sweep_selection h hk hN hr hn p (hz z hzs)
    exact ⟨⟨i,by omega⟩,⟨hi,hv⟩,hw⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
