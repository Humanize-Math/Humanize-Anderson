import Critical.TangentSlotRequest
import Critical.TangentSlotPulseGuard
import Critical.TangentSlotPositions
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulsePastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulsePastSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulsePastBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



variable {f : ℕ} {χ : ℝ} {E : Set (ℕ → Ω)}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem before_pulse (g : Regime C N θ) (hj : j < endIndex)
    (hl : l ∈ between s N θ j) (hi : i < l) (hf : 5 ≤ f)
    (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1)) :
    i < level s N θ j := by
  have he : s.grid.t (l+1) ≤ (rad (j+1))^2 := by
    have hu := (s.grid.logPoint_mono (Finset.mem_Ico.mp hl).2).trans
      (s.scheduled d.fit d.small hj).arc.1
    rw [Mesh.logPoint,min_eq_left (d.between_lt hj hl)] at hu
    exact (Real.sqrt_le_iff.mp
      ((Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) (d.fit.pos hj)).mp hu)).2
  have hw : s.grid.t (l+1) ≤ A^4*(d.site hj.le).S := by
    rw [d.site_time]
    have h' := he.trans (d.fit.site_ratio g (Nat.le_succ j) hj)
    rwa [show 4*(j+1-j) = 4 by omega] at h'
  have ha : 1 < A := by linarith only [s.large]
  by_contra! h
  have ht' := (ht.trans hw).trans (mul_le_mul_of_nonneg_left
    (d.site_earlier hj.le h (hi.trans (d.between_lt hj hl))) (by positivity))
  exact (not_lt.mpr ht') (mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ ha (by omega : 4 < f)) (s.grid.pos _))

def EarlierGuards (p : Tangent.Budget) (ε : ℝ) (x X : TangentV) (j r : ℕ) (χ : ℝ) : Prop :=
  ∀ a, a < j → ∀ ha' : a < endIndex, ∀ k ∈ between s N θ a,
    ∀ i, ∀ hi : i ≤ a+1, a ≤ i+r →
      Guard (d.frozenPointLaw (a+1)) ((h₀).frozen_touch k)
        (d.frozenSensor (hi.trans ha') X k)
        (Real.exp (offsetGain χ/8*A)*d.request p ε x X a)

theorem pulse_interval (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j < endIndex)
    (hi : i < level s N θ j) (hk : k ≤ j) (hr : StopBand (s:=s) (N:=N) (θ:=θ) j o i k) :
    let e := h.geometry d.fit hg hq
    let d₀ := e.budget h.ready
    let H := d.request d₀ e.size x X j
    d.EarlierGuards d₀ e.size x X j o χ →
    ∀ l ∈ Finset.Ico (indices k) i,
      Guard ((ν₀).restrict (d.slotSafe (j+1) E)) ((h₀).frozen_touch l)
        (d.frozenSensor (hk.trans hj.le) X l) (Real.exp (offsetGain χ/8*A)*(A^o*H)) := by
  intro e d₀ H ht l hl
  have hk' : k < j := lt_of_not_ge (fun hh => (not_le.mpr hi)
    ((d.level_le (hk.trans hj.le) hh h).trans hr.2.2.1))
  have hl' : l < level s N θ (j-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact (Finset.mem_Ico.mp hl).2.trans hi
  obtain ⟨a,ha,haj,hla⟩ := slot_interval (i:=k) (j:=j-1) (N:=N) (θ:=θ) s
    (Finset.mem_Ico.mp hl).1 hl' (by omega)
  have he : a < j := by omega
  have hga := ht a he (he.trans hj) l hla k (ha.trans (Nat.le_succ a))
    (haj.trans (Nat.sub_le _ _) |>.trans hr.2.1)
  have hu := d.slot_request h hg hq x X hj.le (r:=o)
    ((Nat.sub_le_iff_le_add.mpr hr.2.1).trans ha) he.le
  have hm : d.slotSafe (j+1) E ⊆ (h₀).frozenSafe (level s N θ (a+1)) :=
    fun z hz => (h₀).frozen_later (d.level_le hj (Nat.succ_le_succ he.le) h) hz.1
  obtain ⟨Y,hY,hy,hb,hc,hd⟩ := hga.mono (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
  have hm' : (ν₀).restrict (d.slotSafe (j+1) E) ≤ d.frozenPointLaw (a+1) :=
    Measure.restrict_mono hm le_rfl
  exact ⟨Y,hY,hy,hb,fun y => (hc y).mono_measure hm',ae_mono hm' hd⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
