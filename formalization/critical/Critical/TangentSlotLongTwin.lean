import Critical.TangentSlotInterior
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotLongTwinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotLongTwinSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotLongTwinBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem before_finish (s : Gauge W φ m B A)
    {i : ℕ} (hi : i ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc i)
    (hy : t ≤ -A/100) (hu : β ≤ 1/100000000) : i < s.grid.k := by
  refine lt_of_le_of_ne hi (fun he => ?_)
  rw [he,s.grid.last_arc,mem_singleton_iff] at ht
  have hw : s.grid.logPoint s.grid.k = -β*A := by
    rw [Mesh.logPoint,min_self,s.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
    ring
  linarith only [s.pos,ht,hy,hw,mul_le_mul_of_nonneg_right hu s.pos.le]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem long_interior (hw : w ∈ Plate β J A) (hi : i < s.grid.k)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {R : ℝ} (hR : A^8*(t₀) ≤ R) :
    0 < R/5+(cost₀) ∧ 0 ≤ m.padding φ (h₀).data.i s.grid i ∧
      2*(R/5+(cost₀))+2*m.padding φ (h₀).data.i s.grid i ≤ R := by
  have hA : 1 ≤ A := by linarith only [s.large]
  have hs : 0 < (t₀) := Real.sqrt_pos.mpr (s.grid.pos _)
  have he := d.slot_mollifier hw hi hB
  have hp : (m.padding φ (h₀).data.i s.grid i) ≤ A^2*(t₀) := by
    unfold Method.padding
    refine max_le ?_ ?_
    · have hφ' : φ.radius ≤ A := by linarith only [hφ,hA]
      exact (mul_le_mul he hφ' φ.radius_nonneg (by positivity)).trans_eq (by ring)
    rw [mul_comm (t₀)]
    exact mul_le_mul_of_nonneg_right (hm.trans (le_self_pow₀ hA (by decide))) hs.le
  have hu : 0 ≤ (m.padding φ (h₀).data.i s.grid i) := by
    unfold Method.padding
    exact le_trans (mul_nonneg (h₀).data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large (by
      exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large])))
        (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  have hR' : 0 < R := lt_of_lt_of_le (by positivity) hR
  refine ⟨by positivity,hu,?_⟩
  have hw' : 40*A^2 ≤ A^8 :=
    (mul_le_mul_of_nonneg_right (by linarith only [s.large] : 40 ≤ A)
      (sq_nonneg _)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ hA (by decide))
  have hh := null_upper (s:=s) hi.le ha
  have ht := Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ i) hi)
  have hn : 0 ≤ Room.saved (s:=s) i := by unfold Room.saved; positivity
  unfold nullRadius at hh
  linarith only [hp,hR,hR',hn,hh,mul_le_mul_of_nonneg_right hw' hs.le,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6*A^2)]

omit [Nonempty Ω] in
theorem long_twin (hw : w ∈ Plate β J A) (hi : i < s.grid.k)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {R : ℝ} (hR : A^8*(t₀) ≤ R) (x : UnitTorus) (v : Input) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
      (z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
        ∀ u : H₀, Inside u x (R/5) → (h₀).tangentJet i z.1 v u = (h₀).tangentJet i z.2 v u) := by
  obtain ⟨hr,hp,hu⟩ := d.long_interior hw hi hB hφ hm ha hR
  have he := (h₀).twin_match hi x hr (show _ ≤ R by linarith only [hu,hp])
  have hg := (ae_restrict_iff' ((h₀).safe_meas hi.le)).mp ((h₀).tangentJet_eq d.room hi.le v)
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [he,(h₀).twin_jet d.room v hi x hr hu,(Twin.first ν₀ hU).quasiMeasurePreserving.ae hg,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hg] with z hz hj h₁ h₂
  refine ⟨fun u h => (h₀).match_potential hz h,?_⟩
  intro h₃ h₄ u h
  rw [h₁ h₃,h₂ h₄]
  exact hj h₃ h₄ u h

end Board
end Gauge
end Critical.Shield.Method.Vary

