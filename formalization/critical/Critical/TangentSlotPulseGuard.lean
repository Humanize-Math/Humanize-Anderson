import Critical.TangentSlotReturn
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseGuardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseGuardSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseGuardBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



variable {E : Set (ℕ → Ω)}

theorem supplied_guard (hs : d.DecisionSignals) (hi : i ≤ endIndex) (X : TangentV)
    (hk : k < s.grid.k) (he : E ⊆ (h₀).safe k) (x : UnitTorus) {R : ℝ} (hr : 0 ≤ R)
    (h : Guard ((ν₀).restrict E) ((h₀).frozen_touch k) (d.frozenSensor hi X k) L) :
    ∃ Y : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ Y z) ∧
      Bound ((ν₀).restrict E) 128 Y (sensorBudget m R*L) ∧
      ∀ z a, dist a x ≤ R*Real.sqrt (s.grid.t (k+1)) → |d.pastRate hi X k z a| ≤ Y z := by
  rw [d.frozen_sensor_same hs hi X hk] at h
  obtain ⟨U,hU,hu,hb,hp,hG⟩ := h
  have hL := (hp x).pos
  have hh := (h₀).mask_local_moment hk (forward (r₀) w.2.1.2.1 X) (d.supplied X hi k)
    (E:=E) (by decide : 0 < (128:ℕ)) hL hr U hU hu hb
    (fun y => by simpa using (hp y).upper) x
  have hv : (ν₀).restrict E ≤ (ν₀).restrict ((h₀).safe k) :=
    Measure.restrict_mono he le_rfl
  have hv' := ae_mono hv (d.supplied_sensor hs hi X hk)
  obtain ⟨Y,hY,hy,hy',hq⟩ := hh ((hG.and hv').mono (fun z hz a _ hne u hu' => by
    rw [hz.2]
    exact hz.1 u ((h₀).frozen_touched k z a u (by rwa [←hs.mask hk]) hu')))
  exact ⟨Y,hY,⟨mul_nonneg (sensorBudget_nonneg _ _) hL,hy,hy'⟩,hq⟩

theorem pulse_guards (hs : d.DecisionSignals) (hi : i ≤ endIndex) (X : TangentV)
    (hl : l ≤ s.grid.k) (he : E ⊆ (h₀).safe l) (x : UnitTorus) {R : ℝ} (hr : 0 ≤ R)
    (hL : 0 ≤ L)
    (h : ∀ k ∈ Finset.Ico (indices i) l,
      Guard ((ν₀).restrict E) ((h₀).frozen_touch k) (d.frozenSensor hi X k) L) :
    ∃ Y : ℕ → (ℕ → Ω) → ℝ, (∀ k ∈ Finset.Ico (indices i) l, ∀ z, 0 ≤ Y k z) ∧
      Bound ((ν₀).restrict E) 128 (fun z => ∑ k ∈ Finset.Ico (indices i) l, Y k z)
        ((q.setup.loss.K*A)*(sensorBudget m R*L)) ∧
      ∀ k ∈ Finset.Ico (indices i) l, ∀ z a, dist a x ≤ R*Real.sqrt (s.grid.t (k+1)) →
        |d.pastRate hi X k z a| ≤ Y k z := by
  let T := Finset.Ico (indices i) l
  have hh (k) (hk : k ∈ T) := d.supplied_guard hs hi X
    ((Finset.mem_Ico.mp hk).2.trans_le hl)
    (he.trans (Shot.later_safe (h₀) (Finset.mem_Ico.mp hk).2.le)) x hr (h k hk)
  choose! Y hY hb hy using hh
  refine ⟨Y,hY,?_,hy⟩
  have hh : T.card ≤ s.grid.k := by unfold T; rw [Nat.card_Ico]; omega
  exact (Bound.uniform_sum (T:=Y) (by decide : (128:ℕ) ≠ 0) T hb).mono
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans s.grid.count)
      (mul_nonneg (sensorBudget_nonneg _ _) hL))

end Board
end Gauge
end Critical.Shield.Method.Vary
