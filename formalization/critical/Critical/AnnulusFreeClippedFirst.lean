import Critical.AnnulusFreeClippedWindows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointClippedFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusFreePointClippedFirstSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointClippedFirstBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




/-- Only the L¹ size of the original scalar measurement on the chosen good set. -/
def FirstClip (X : TangentV) (j : ℕ) : Prop :=
  ∀ hj : j < endIndex, ∀ᵐ t ∂(volume : Measure UnitTorus),
    ∀ i : FreeSum.Cell (Tangent.Radii.order N A θ j),
      ∫ z in d.good, |d.reading hj X (tile t i) z| ∂ν₀ ≤
        Real.exp (9*A)*Shot.factor A (r₀) w.2.1.2.1 X

variable {d}
theorem FirstClip.admissible (h : d.FirstClip X j)
    (hm : d.Retention) (ha : d.SafeCost)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hh : 0 ≤ H) : d.AdmissibleClips X j H := by
  refine Or.inr ?_
  intro hj
  filter_upwards [h hj] with t ht
  intro i
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos _ _ _ _
  let Y := fun z => |d.reading hj X (tile t i) z|
  have hY : IntegrableOn Y d.good (ν₀) := by
    have hu := (d.live_uncut hj t i hm ha hhi hf hn hh).mono_measure
      (Measure.restrict_mono (d.safe j hj) le_rfl)
    refine (hu.mem.integrable (by norm_num)).abs.congr ?_
    filter_upwards [ae_restrict_mem d.measured] with z hz
    exact congrArg abs (d.fullRead_good hj X t i hz)
  let F := d.good.indicator Y
  let b := Real.exp (10*A)*c
  have hb : 0 < b := mul_pos (Real.exp_pos _) hc
  have hF : Integrable F (ν₀) := (integrable_indicator_iff d.measured).mpr hY
  have h₀' : ∀ᵐ z ∂ν₀, 0 ≤ F z :=
    .of_forall fun z => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hx : ∫ z, F z ∂ν₀ ≤ Real.exp (9*A)*c := by
    unfold F
    rw [integral_indicator d.measured]
    exact ht i
  let U := {z | b ≤ F z}
  refine ⟨toMeasurable (ν₀) U,measurableSet_toMeasurable _ _,?_,?_⟩
  · have hm' := (mul_meas_ge_le_integral_of_nonneg h₀' hF b).trans hx
    rw [Measure.real,measure_toMeasurable]
    apply le_of_mul_le_mul_left _ hb
    refine le_trans hm' ?_
    have h₁ : 0 < N := by linarith
    have h₂ : N ≤ Real.exp A := by linarith only [d.fit.low,Real.add_one_le_exp A]
    rw [←div_eq_mul_inv,le_div_iff₀ h₁]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ Real.exp (9*A)*c)).trans_eq ?_
    unfold b
    rw [mul_right_comm,←Real.exp_add]
    ring_nf
  · intro z hz h'
    refine subset_toMeasurable (ν₀) U (show z ∈ U from ?_)
    change b ≤ d.good.indicator Y z
    rw [Set.indicator_of_mem hz]
    exact h'.le

end Board
end Gauge
end Critical.Shield.Method.Vary
