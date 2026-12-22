import Critical.TangentSlotWindow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotTwinEntryTag : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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

local instance slotEntrySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotEntryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

open Alarm.OffBall.Collar

local notation "window₀" => A^4*(t₀)


open Shot
local notation "size₀" => A^3*(t₀)

theorem frozen_evaluation (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k)
    (x : UnitTorus × UnitTorus) (z : ℕ → Ω) :
    frozenEntry s i 1 (d.frozenOld hk X hi) x z =
    slotKernel ((h₀).frozenFace hi) z (passing w A (r₀) X).2.1
      (d.frozenState ((pause_le s N θ k i).trans hk) X z i) x.1 x.2 := by
  unfold frozenEntry slotKernel
  have hh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a = b) (T : Op) :
      a^3 * ‖physicalHeatSmoothedKernel (warm_pos ha) T x‖ =
      b^3 * ‖physicalHeatSmoothedKernel (warm_pos hb) T x‖ := by subst b; rfl
  rw [one_mul]
  exact hh (s.grid.pos _) ((h₀).frozenFace hi).positive ((h₀).frozen_time hi).symm _

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_mini {f : ℕ} (hA : 32770 ≤ A)
    (hl : l < s.grid.k) (hf : 60 ≤ f) (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1)) :
    9*(256*(size₀)) ≤ 1 := by
  have ha : 1 ≤ A := by linarith only [hA]
  have hb : sensorRadius s l ≤ 1 := div_le_one_of_le₀
    ((Real.sqrt_le_one.mpr (s.grid.unit _ hl)).trans (one_le_pow₀ ha)) (by positivity)
  have hc : 9*(256*A^3) ≤ A^10 := by
    refine le_trans (b:=A*A^3) ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ A^3 by positivity),
        show 0 ≤ A^3 by positivity]
    rw [←pow_succ']
    exact pow_le_pow_right₀ ha (by decide)
  rw [← mul_assoc 256,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc
    (Real.sqrt_nonneg _)).trans ((slot_gap s hf ht).trans hb)

theorem paused_entry (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1))
    (hA : 32770 ≤ A) {E L : ℝ} (hh : SlotSize ((h₀).frozenFace hi) (size₀) L E)
    (x : UnitTorus × UnitTorus) :
    let T (z : ℕ → Ω) := d.frozenState ((pause_le s N θ k i).trans hk) X z i
    let Y := frozenEntry s i 1 (d.frozenOld hk X hi) x
    ∀ᵐ z ∂twins W (testing (sensorRadius s l) x.2),
      z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
      ‖Y z.1 - Y z.2‖ ≤ 4096*L^11*Real.sqrt E *
        ((1+‖kinetic (passing w A (r₀) X).2.1‖)+(‖T z.1‖+‖T z.2‖)) := by
  intro T Y
  let U := testing (sensorRadius s l) x.2
  have hn := (Twin.second ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving.ae
    (d.paused_reach hs hk X hi)
  have h₁ : 1 ≤ A := by linarith only [hA]
  have h₂ : (t₀) ≤ (size₀) := le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ h₁)
  have h₃ : 32770*(size₀) ≤ (window₀) := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
      (by positivity : 0 ≤ A^3)).trans_eq (by ring)) (Real.sqrt_nonneg _)
  have h₄ : (size₀) ≤ (window₀) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h₁ (by decide)) (Real.sqrt_nonneg _)
  have h₅ : 0 ≤ (window₀) := by positivity
  filter_upwards [d.paused_pair hd hs hk X hi hw nh hB hφ hm ha hf ht x.2,hn] with z hz hT hu hv
  unfold Y
  rw [d.frozen_evaluation,d.frozen_evaluation]
  refine hh.compare (passing w A (r₀) X).2.1 (T z.2) (T z.1) ?_ ?_ ?_
  · intro hx u h
    rw [(h₀).frozen_field hi hd,(h₀).frozen_field hi hd]
    apply hz.1
    rcases h with h|h
    · filter_upwards [h] with p hp
      intro he
      apply hp
      intro hy
      apply he
      exact (dist_triangle p x.1 x.2).trans
        ((add_le_add (show dist p x.1 ≤ (size₀) from hy) hx).trans
          (by linarith only [h₃,h₅]))
    exact h.mono (by linarith only [h₄,h₅])
  · intro u v hf' hg'
    exact hz.2 hu hv _ u v (hf'.mono h₄) (hg'.mono h₄)
  · intro hxy u v hf' hg'
    rw [←inner_conj_symm]
    have he : (size₀) + (t₀) + (size₀) < dist x.2 x.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,Real.sqrt_nonneg (s.grid.t (i+1))]
    rw [hT hv hg' hf' he,map_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
