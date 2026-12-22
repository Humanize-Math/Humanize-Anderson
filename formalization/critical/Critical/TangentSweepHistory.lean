import Critical.TangentSlotHistory
import Critical.TangentSlotPulsePast
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance sweepHistorySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepHistoryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


theorem sweep_history (hs : d.DecisionSignals) (h : Regime C N θ)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (x X : TangentV) (hk : k ≤ endIndex) (hi : i < k) (ho : k ≤ i+o) :
    let e := h.geometry d.fit hg hq
    let d₀ := e.budget h.ready
    let H := d.request d₀ e.size x X k
    d.ActiveViews d₀ e.size x X o →
    ∀ l ∈ Finset.Ico (indices i) (indices k),
      Guard ((ν₀).restrict ((h₀).safe (indices k))) ((h₀).frozen_touch l)
        (d.frozenSensor (hi.le.trans hk) X l) (Real.exp (offsetGain 1/8*A)*(A^o*H)) := by
  intro e d₀ H ht l hl
  have hl' : l < level s N θ (k-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact (Finset.mem_Ico.mp hl).2
  obtain ⟨a,ha,hak,hla⟩ := slot_interval (i:=i) (j:=k-1) (N:=N) (θ:=θ) s
    (Finset.mem_Ico.mp hl).1 hl' (by omega)
  have he : a < k := by omega
  have hga := ht a (he.trans_le hk) l hla i (ha.trans (Nat.le_succ a)) (he.le.trans ho)
  have hu := d.slot_request h hg hq x X hk (r:=o)
    ((Nat.sub_le_iff_le_add.mpr ho).trans ha) he.le
  have hm : (h₀).safe (indices k) ⊆ (h₀).frozenSafe (level s N θ (a+1)) := by
    rw [← hs.safe (s.scheduled d.fit d.small hk).bound]
    exact (h₀).frozen_later (d.level_le hk he h)
  have hn : 0 ≤ d.request d₀ e.size x X a := d.request_pos d₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X
    (he.le.trans hk)
  have hh : A/32000 ≤ offsetGain 1/8*A := by
    norm_num [offsetGain]
    linarith only [s.pos]
  obtain ⟨Y,hY,hy,hb,hc,hd⟩ := hga.mono (mul_le_mul (Real.exp_le_exp.mpr hh) hu
    hn (Real.exp_pos _).le)
  have hm' : (ν₀).restrict ((h₀).safe (indices k)) ≤ d.frozenPointLaw (a+1) :=
    Measure.restrict_mono hm le_rfl
  exact ⟨Y,hY,hy,hb,fun y => (hc y).mono_measure hm',ae_mono hm' hd⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
