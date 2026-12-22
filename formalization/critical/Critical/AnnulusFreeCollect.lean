import Critical.AnnulusFreePaymentCost
import Critical.AnnulusFreeDualTail
import Critical.AnnulusFreeClipPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeReceiptTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusFreeReceiptTailSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreeReceiptTailBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




/-- Only tapes safe at the current readout enter the comparison. -/
def SavedPair (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (r : ℝ) : Prop :=
  let Z := (h₀).safe (level s N θ j)
  Capped ((Twin.law (ν₀) (d.localRead_le hj t i)).restrict (Z ×ˢ Z)) 128
    (fun p => d.cellProbe hj t i (d.current hj.le hj.le X p.1 -
      d.current hj.le hj.le X p.2)) r

def Overflow (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (r : ℝ) : Prop :=
  Capped ((ν₀).restrict d.good) 128 (fun z => max 0
    (|d.reading hj X (tile t i) z|-Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X)) r

theorem collapse_saved (hj : j < endIndex) (X : TangentV)
    (t : UnitTorus) (i : C₁)
    (hb : d.RowBudget) (hm : d.Retention)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hw : (2*(|M * Real.log N| + 1))^4 ≤ N)
    (hp : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hs : d.SavedPair hj X t i (N^(-1/7:ℝ)*H))
    (hv : d.Overflow hj X t i (N^(-1/7:ℝ)*H)) :
    let r := N^(-1/7:ℝ)*H
    Bound ν₀ 128 (fun z => d.centeredMeasurement hj X t i z -
      Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (r+(r+r)+(r+r)+(r+r)) := by
  intro r
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos _ _ _ _
  let Y := d.fullRead hj X t i
  let F := (d.walk X (j+1) j).read (tile t i)
  have hF : Measurable F :=
    (d.walk X (j+1) j).measured.comp (measurable_const.prodMk measurable_id)
  obtain ⟨D,hY,hD⟩ := d.fullRead_price hj t i hb hm hh hf hn hw
  have hD := hD.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hn] : 1 ≤ N)
      (by norm_num : (-1/6:ℝ) ≤ -1/7))
    (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)))
  have hF' : F =ᵐ[ν₀] d.good.indicator (fun z => Shot.trim A (Y z/c)) := by
    filter_upwards [d.row_formula (k:=j+1) hj X (Nat.lt_succ_self j)] with z hz
    unfold F
    rw [hz]
    by_cases hz' : z ∈ d.good
    · rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz']
      simp only [Y,c,d.fullRead_good hj X t i hz']
    rw [Set.indicator_of_not_mem hz',Set.indicator_of_not_mem hz']
  have hv' : Capped ((ν₀).restrict d.good) 128
      (fun z => max 0 (|Y z|-Real.exp (10*A)*c)) r := by
    refine Capped.major hv ?_
    filter_upwards [ae_restrict_mem d.measured] with z hz
    simp only [Y,c,d.fullRead_good hj X t i hz,le_refl]
  have hclip := Shot.clipped_tail hY d.measured hp
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans hD) hF hF' hc hv'
  let Z := (h₀).safe (level s N θ j)
  have hz : MeasurableSet Z := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (d.safe j hj))).trans hp
  have hpair := Twin.safe_refresh (hm:=d.localRead_le hj t i) hY hz hw' hD
  have hi := d.row_direction_zero hj.le X hb (d.cellProbe hj t i)
  have hfi : Integrable F (ν₀) :=
    (integrable_const (Real.exp (10*A))).mono' hF.aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using
        (d.walk X (j+1) j).bound (tile t i) z)
  have hdiff : ∀ z z', Y z-Y z' =
      d.centeredMeasurement hj X t i z-d.centeredMeasurement hj X t i z' :=
    fun z z' => sub_sub_sub_cancel_right _ _ _
  have href : Bound (Twin.law (ν₀) (d.localRead_le hj t i)) 128
      (fun z => d.centeredMeasurement hj X t i z.1-d.centeredMeasurement hj X t i z.2)
      (r+(r+r)) := by
    simp_rw [←hdiff]
    apply hpair
    refine Capped.major hs ?_
    filter_upwards [ae_restrict_mem (hz.prod hz)] with z hz'
    change ‖Y z.1-Y z.2‖ ≤ _
    rw [hdiff,centeredMeasurement,centeredMeasurement,d.row_direction_at hj.le X z.1 hz'.1,
      d.row_direction_at hj.le X z.2 hz'.2,←map_sub,sub_sub_sub_cancel_right]
  refine Twin.centered_residual (d.localRead_le hj t i) (by decide : (128:ℕ) ≠ 0) hc
    (d.row_conditional hj X t i) hi.1 hi.2 hfi href
      (d:=d.cellProbe hj t i (d.centeringShift hj X)) ?_
  simpa only [fullRead,sub_right_comm] using hclip

end Board
end Gauge
end Critical.Shield.Method.Vary
