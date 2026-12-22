import Critical.TangentSlotNearCombined
import Critical.TangentSlotSlopePower
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSlopePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotSlopePriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSlopePriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




theorem power_line_price (q : Plan β) (hθ : 0 < θ) :
    ∀ᶠ A in atTop, ∀ {l : ℕ}, (l:ℝ) ≤ q.setup.loss.K*A →
      pulseLinePrice q l (Real.exp (A^(θ/8))) (Real.exp (A^(θ/8))) ≤ Real.exp (A^(θ/4)) := by
  let L := pulseConst/β*q.setup.M
  let K := q.setup.loss.K
  have hp := pulse_const_nonneg
  have hm := q.setup.nonneg
  have hβ := q.beta
  have hL : 0 ≤ L := by unfold L; positivity
  have hn : 0 < θ/8 := by positivity
  filter_upwards [Room.PlaneCost.power_cost (8+K*L) hn,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hn).eventually (eventually_ge_atTop 3)] with A hc ha hu l hl
  have hA := zero_lt_one.trans_le ha
  have hh : 1 ≤ Real.exp (A^(θ/8)) := Real.one_le_exp_iff.mpr (by positivity)
  have he : 8+l*L ≤ Real.exp (A^(θ/8)) := by
    refine le_trans ?_ hc
    have hi := mul_le_mul_of_nonneg_right hl hL
    unfold K
    linarith only [hi,ha]
  let Z := Real.exp (A^(θ/8))
  have hz : 0 < Z := Real.exp_pos _
  calc
    _ ≤ (8+l*L)*Z*Z := by
      unfold pulseLinePrice L
      change 8*Z + l*(pulseConst/β)*q.setup.M*Z*Z ≤ _
      have hu' : Z ≤ Z*Z := le_mul_of_one_le_right hz.le hh
      linarith only [hu']
    _ ≤ Z*Z*Z := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hz.le) hz.le
    _ ≤ _ := by
      unfold Z
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
        show θ/4=θ/8+θ/8 by ring,Real.rpow_add hA]
      nlinarith only [hu]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem power_line (hQ : d.PulsePrices c (A^(θ/8)/A))
    (hf : ∀ {l : ℕ}, (l:ℝ) ≤ q.setup.loss.K*A →
      pulseLinePrice q l (Real.exp (A^(θ/8))) (Real.exp (A^(θ/8))) ≤ Real.exp (A^(θ/4))) :
    d.PulseSlope i c := by
  intro hi p
  let a := d.site hi
  have hl := (d.level_open hi).le
  have ht := (s.scheduled d.fit d.small hi).arc
  obtain ⟨E,hm,he,hz⟩ := hQ hl ht (d.radius_upper hi)
  refine ⟨E,hm,he,?_⟩
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  have hs : s.grid.t (indices i) ≤ a.S := (s.grid.onArc hl ht).before
  have hu : a.S ≤ 1 := (h₀).observation_time hl ht
  have ha := s.pos
  have hc : 1 ≤ Real.exp (A^(θ/8)) := Real.one_le_exp_iff.mpr (by positivity)
  filter_upwards [hz] with z h hnot
  obtain ⟨_,hR,hE,hC⟩ := h hnot
  rw [div_mul_cancel₀ _ s.pos.ne'] at hE hC
  exact (d.pulse_line_bound a p z hE hl (Nat.floor_le s.pos.le) hn hs hu hc
    (zero_le_one.trans hc) hC hR).trans (div_le_div_of_nonneg_right
      (hf ((Nat.cast_le.mpr hl).trans s.grid.count)) (pow_nonneg a.positive.le _))


end Board
end Gauge
end Critical.Shield.Method.Vary
