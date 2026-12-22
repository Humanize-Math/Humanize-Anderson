import Critical.TangentSlotNearEast
import Critical.TangentSlotNearWest
import Critical.TangentSlotNearReach
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearCopyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

local instance slotNearCopySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearCopyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot
local notation "sizeᵢ" => A^3*(rad i)


theorem live_separate (hs : d.DecisionSignals) (h : Regime C N θ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (p : Ends)
    {E L : ℝ} (hh : SlotSize (d.site hi) (sizeᵢ) L E) (hH : 0 < H)
    (hx : 32769*(sizeᵢ) < dist p.1 p.2) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (indices i) →
      ‖Reading.report (d.site hi).positive (d.current hi hk X z) p‖ ≤
        4096*L^11*Real.sqrt E*(H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ + ‖d.force hi hk X z‖) := by
  obtain ⟨_,_,h₁⟩ := d.scheduled_radius h hi
  have ha := d.fit.positive.le.trans d.fit.low
  have hp := d.fit.pos hi
  have h₂ : Real.sqrt (s.grid.t (indices i+1)) ≤ 2*(sizeᵢ) :=
    h₁.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le
      (one_le_pow₀ ha)) (by norm_num))
  filter_upwards [d.live_reach hs h hi hk X] with z hz hv
  rw [d.current_eq]
  refine hh.report_west _ _ hH hx ?_
  intro u v hu hv'
  rw [←inner_conj_symm]
  have he : (sizeᵢ) + Real.sqrt (s.grid.t (indices i+1)) + (sizeᵢ) < dist p.2 p.1 := by
    rw [dist_comm]
    linarith only [hx,h₂,Real.sqrt_nonneg (s.grid.t (indices i+1))]
  rw [hz hv hv' hu he,map_zero]

theorem live_replicate (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (h : Regime C N θ) (hθ : 0 < θ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (X : TangentV) (hw : w ∈ Plate β J A) {S F : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hu : s.grid.t (indices i) ≤ S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (hL : (20*m.dependency)*A*rad i ≤ R)
    (hM : 32770*(sizeᵢ) ≤ R/10)
    (x : UnitTorus) (p : Ends) (hx : dist p.2 x ≤ R/10)
    {E L : ℝ} (hh : SlotSize (d.site hi) (sizeᵢ) L E) (hH : 0 < H) :
    ∀ᵐ z ∂twins W (testing R x),
      z.1 ∈ (h₀).safe (indices i) → z.2 ∈ (h₀).safe (indices i) →
      ‖Reading.report (d.site hi).positive (d.current hi hk X z.1) p -
        Reading.report (d.site hi).positive (d.current hi hk X z.2) p‖ ≤
        4096*L^11*Real.sqrt E*((H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖) +
          (‖d.force hi hk X z.1‖+‖d.force hi hk X z.2‖)) := by
  obtain ⟨_,_,h₁⟩ := d.scheduled_radius h hi
  have ha := d.fit.positive.le.trans d.fit.low
  have hp := d.fit.pos hi
  have h₂ : Real.sqrt (s.grid.t (indices i+1)) ≤ 2*(sizeᵢ) :=
    h₁.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le
      (one_le_pow₀ ha)) (by norm_num))
  have h₃ : 0 ≤ (sizeᵢ) := by positivity
  have hv := d.live_reach hs h hi hk X
  filter_upwards [d.live_kit hd h hθ hi hk X hw ht hu hF hr hL x,
    (Twin.second ν₀ (OffBall.rawInfo W (testing R x)).le).quasiMeasurePreserving.ae hv]
    with z hz hT hz₁ hz₂
  rw [d.current_eq,d.current_eq]
  have move (y : UnitTorus) (hy : dist y x ≤ 32769*(sizeᵢ) + R/10)
      (u : Dᵣ) (hu' : Inside (u:H₀) y (sizeᵢ)) : Inside (u:H₀) x (R/5) := by
    filter_upwards [hu'] with v hv'
    intro he
    apply hv'
    intro hq
    apply he
    exact (dist_triangle v y x).trans
      ((add_le_add (show dist v y ≤ (sizeᵢ) from hq) hy).trans (by linarith only [hM]))
  have hq : dist p.2 x ≤ 32769*(sizeᵢ) + R/10 := by linarith only [h₃,hx]
  refine hh.report_east _ _ _ hH ?_ ?_ ?_
  · intro hxy u h'
    apply (show s.potentialAt (indices i) w z.1 (u:H₀) = s.potentialAt (indices i) w z.2 (u:H₀) →
        (d.site hi).b.V z.1 (u:H₀) = (d.site hi).b.V z.2 (u:H₀) by
      rw [(h₀).potential,(h₀).potential]; exact fun h => h)
    apply hz.1
    rcases h' with h'|h'
    · exact move p.1 ((dist_triangle _ p.2 _).trans (add_le_add hxy hx)) u h'
    exact move p.2 hq u h'
  · intro u v _ hv'
    rw [hz.2 hz₁ hz₂ (v:H₀) (move p.2 hq v hv')]
  · intro hxy u v hu' hv'
    rw [←inner_conj_symm]
    have he : (sizeᵢ) + Real.sqrt (s.grid.t (indices i+1)) + (sizeᵢ) < dist p.2 p.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,Real.sqrt_nonneg (s.grid.t (indices i+1))]
    rw [hT hz₂ hv' hu' he,map_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
