import Critical.TangentSlotNearClear
import Critical.TangentSlotNearMix
import Critical.TangentThermalPresamples
import Critical.MeterSensorSilent
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearLagFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearLagSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearLagBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




def biasSteps (θ : ℝ) : ℕ := 4*(pdepth θ 32+2)

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem old_lag (h : Regime C N θ) (hj : j < endIndex)
    (hj' : pdepth θ 32 < j)
    (hi : i = j-(pdepth θ 32+1)) (hij : i ≤ j)
    (hl : l ∈ Set.Icc (indices j) (indices (j+1)))
    {t : ℝ} (ht : t ∈ Icc (rtime j) (rtime (j+1))) :
    let b := d.site (hij.trans hj.le)
    l < s.grid.k ∧ indices i ≤ l ∧ nearFace s N θ j = indices i ∧
    A^32*rad i ≤ Real.exp t ∧ 4*b.S ≤ Real.exp t^2 ∧
    Real.exp t^2/b.S ≤ A^(biasSteps θ) ∧ rad (j-1) ≤ Real.exp t := by
  intro b
  have hn := d.fit.positive.le.trans d.fit.low
  have hi' := hij.trans hj.le
  have hs : b.S = rad i^2 := d.site_time hi'
  have hgap : A^32*rad i < rad j := by
    have hN : 2 ≤ N := by linarith only [s.large,d.fit.high]
    by_contra! hh
    have hh' := span_depth d.fit hN hj.le hij hh
    omega
  have hu := (Real.log_le_iff_le_exp (d.fit.pos hj.le)).mp ht.1
  have hr := hgap.le.trans hu
  refine ⟨hl.2.trans_lt ((d.level_le (le_refl _) hj h).trans_lt d.last_interior),
    (d.level_le hj.le hij h).trans hl.1,?_,hr,?_,?_,
    (d.fit.site_le h (Nat.sub_le _ _) hj.le).trans hu⟩
  · rw [nearFace,if_neg (not_le.mpr hj'),hi]
    rfl
  · have hh : 2*rad i ≤ Real.exp t := (mul_le_mul_of_nonneg_right
      ((by linarith only [s.large] : 2 ≤ A).trans (le_self_pow₀ hn (by decide : (32:ℕ) ≠ 0)))
      (d.fit.pos hi').le).trans hr
    rw [hs]
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two (d.fit.pos hi').le) hh 2]
  · rw [div_le_iff₀ b.positive,hs]
    have hm := (Real.le_log_iff_exp_le (d.fit.pos hj)).mp ht.2
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hm 2).trans
      ((d.fit.site_ratio h (hij.trans (Nat.le_succ j)) hj).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by unfold biasSteps;omega))
          (sq_nonneg _)))

theorem narrow_zone {r F : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hn : 1 ≤ N) (hF : 1 ≤ F)
    (hz : Cubic.Warm.zone N F θ (r^2) ≤ R) : r ≤ R := by
  rw [Cubic.Warm.zone,Real.sqrt_sq hr.le] at hz
  have hp := Real.log_nonneg hn
  exact (le_mul_of_one_le_left hr.le (one_le_mul_of_one_le_of_one_le hF
    ((Real.one_le_rpow hn (by positivity : 0 ≤ θ/2)).trans (le_add_of_nonneg_right hp)))).trans hz

end Board
end Gauge
end Critical.Shield.Method.Vary
