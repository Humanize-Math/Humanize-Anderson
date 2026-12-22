import Critical.AnnulusFreeClippedLocal
import Critical.AnnulusFreeClippedCube
import Critical.AnnulusFreeClippedRoom
import Critical.AnnulusFreeSaved

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointClippedPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusFreePointClippedPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointClippedPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




open scoped ProbabilityTheory

def clip_test (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) : Prop :=
  ∃ U : Set (ℕ → Ω), MeasurableSet U ∧ (ν₀).real U ≤ N⁻¹ ∧
    ∀ z ∈ d.good, Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X <
      |d.reading hj X (tile t i) z| → z ∈ U

def uncutRead (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) :=
  (ν₀)[d.centeredMeasurement hj X t i | d.localRead hj t i]

theorem clipped_price (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : d.RowBudget) (hm : d.Retention) (hs : d.SafeCost)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hq : Shortage N θ M)
    (ht : θ ≤ 1/100000000) (hlarge : 4096 ≤ allowance N θ)
    (hp : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hw : d.SavedPair hj X t i (N^(-1/7:ℝ)*H))
    (hv : d.clip_test hj X t i) :
    let r := N^(-1/7:ℝ)*H
    let R := (load₀).D j X + reserve N H/2
    let G := d.uncutRead hj X t i
    Bound ν₀ 128 G (allowance N θ*R/8) ∧
      Bound ν₀ 128 (fun z => d.centeredMeasurement hj X t i z - G z) (3*r) ∧
      Bound ν₀ 2 (fun z => G z - Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z)
        ((N^θ)⁻¹*R) := by
  intro r R G
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos _ _ _ _
  let Y := d.fullRead hj X t i
  let F := (d.walk X (j+1) j).read (tile t i)
  have hF : Measurable F :=
    (d.walk X (j+1) j).measured.comp (measurable_const.prodMk measurable_id)
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have h₀' := clipped_room hq hlarge ht (d.reading_nonnegative X j hj.le).1 hh'
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=allowance N θ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨D,hY,hD⟩ := d.fullRead_price hj t i hb hm hh hf hn hsmall
  have hD' := hD.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-1/6:ℝ) ≤ -1/7)) hh')
  have hX := d.live_uncut hj t i hm hs hh hf hn hh'
  let S := (h₀).safe (level s N θ j)
  have hS : MeasurableSet S := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  have hS' := (measureReal_mono (Set.compl_subset_compl.mpr (d.safe j hj))).trans hp
  have hi := d.row_direction_zero hj.le X hb (d.cellProbe hj t i)
  have h₁ : Bound ν₀ 128 G (2*(2*cellPrice N M*R+r)) ∧
      Bound ν₀ 128 (fun z => d.centeredMeasurement hj X t i z - G z) (3*r) := by
    refine Twin.conditional_row (a:=-d.cellProbe hj t i (d.centeringShift hj X))
      (d.localRead_le hj t i) hi.1 hi.2 ?_ hS hS' hD' ?_ ?_
    · simpa only [fullRead,sub_eq_add_neg,centeredMeasurement] using hY
    · simpa only [fullRead,sub_eq_add_neg,centeredMeasurement] using hX.capped
    refine Capped.major hw ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    unfold centeredMeasurement
    rw [d.row_direction_at hj.le X z.1 hz.1,
      d.row_direction_at hj.le X z.2 hz.2,←map_sub,sub_sub_sub_cancel_right]
  refine ⟨h₁.1.mono h₀'.1,h₁.2,?_⟩
  have hF' : F =ᵐ[ν₀] d.good.indicator (fun z => Shot.trim A (Y z/c)) := by
    filter_upwards [d.row_formula (k:=j+1) hj X (Nat.lt_succ_self j)] with z hz
    unfold F
    rw [hz]
    by_cases hz' : z ∈ d.good
    · rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz']
      simp only [Y,c,d.fullRead_good hj X t i hz']
    rw [Set.indicator_of_not_mem hz',Set.indicator_of_not_mem hz']
  obtain ⟨U,hU,hτ,hu⟩ := hv
  have hclip := Shot.clipped_second hY d.measured hp
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans hD') hF hF' hc
      (hX.mono_measure (Measure.restrict_mono (d.safe j hj) le_rfl)) hU hτ
      (fun z hz => by rw [d.fullRead_good hj X t i hz]; exact hu z hz)
  have hfi : Integrable F (ν₀) :=
    (integrable_const (Real.exp (10*A))).mono' hF.aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using
        (d.walk X (j+1) j).bound (tile t i) z)
  exact (Twin.projected_clipping (d.localRead_le hj t i)
    (by decide : (2:ℕ) ≠ 0) (d.row_conditional hj X t i) hi.1 hi.2 hfi
    (d:=d.cellProbe hj t i (d.centeringShift hj X)) hclip).mono h₀'.2

end Board
end Gauge
end Critical.Shield.Method.Vary
