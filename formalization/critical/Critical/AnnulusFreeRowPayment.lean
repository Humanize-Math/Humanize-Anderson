import Critical.AnnulusFreeRepresentative
import Critical.AnnulusFreeOffsetPrice
import Critical.AnnulusFreeExactCenter
import Critical.AnnulusEvenExcess




noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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

local instance annularWhirlPaidSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlPaidBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N



/-- The excluded tapes include the clipping failure. The common translation
between the two centering constants is removed before paying for the tail. -/
structure RowDeviation (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (a b : ℝ) (S : Set (ℕ → Ω)) : Prop where
  measured : MeasurableSet S
  good : ∀ᵐ z ∂ν₀, z ∉ S → z ∈ d.good ∧
    |d.reading hj X (tile t i) z| ≤ Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X
  refresh : Bound (Twin.law (ν₀) (d.localRead_le hj t i)) 128
    (fun p => d.centeredMeasurement hj X t i p.1-d.centeredMeasurement hj X t i p.2) a
  excluded : Bound ((ν₀).restrict S) 128 (fun z =>
    d.centeredMeasurement hj X t i z - Shot.factor A (r₀) w.2.1.2.1 X *
      (d.walk X (j+1) j).read (tile t i) z - d.cellProbe hj t i (d.centeringShift hj X)) b

variable {a b δ : ℝ} {S : Set (ℕ → Ω)}

theorem window_cancel (hj : j < endIndex) (hb : d.RowBudget) (X : TangentV)
    (t : UnitTorus) (i : C₁) (hq : d.RowDeviation hj X t i a b S) :
    Bound ν₀ 128 (fun z => d.centeredMeasurement hj X t i z -
      Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (a+b+b) := by
  let T := d.walk X (j+1) j
  have hg : Measurable (T.read (tile t i)) :=
    T.measured.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (T.read (tile t i)) (ν₀) :=
    (integrable_const (Real.exp (10*A))).mono' hg.aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using T.bound (tile t i) z)
  have hz := d.row_direction_zero hj.le X hb (d.cellProbe hj t i)
  have hc := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine Twin.centered_refresh (d.localRead_le hj t i) (by decide : (128:ℕ) ≠ 0) hc
    (d.row_conditional hj X t i) hz.1 hz.2 hi hq.refresh hq.measured ?_ hq.excluded
  filter_upwards [hq.good,d.row_formula (k:=j+1) hj X (Nat.lt_succ_self j)] with z hm hread
  intro hS
  obtain ⟨hu,hclip⟩ := hm hS
  have hu' : |d.reading hj X (tile t i) z / Shot.factor A (r₀) w.2.1.2.1 X| ≤ Real.exp (10*A) := by
    rw [abs_div,abs_of_pos hc]
    exact (div_le_iff₀ hc).mpr hclip
  obtain ⟨hl,hr⟩ := abs_le.mp hu'
  rw [hread (tile t i),Set.indicator_of_mem hu, Shot.trim,min_eq_right hr,max_eq_right hl,
    mul_div_cancel₀ _ hc.ne']
  exact d.centered_on_good hj X t i z hu

theorem row_payment (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hr : Regime C N θ) (X : TangentV) (t : UnitTorus) (i : C₁)
    (hq : Bound ν₀ 128 (fun z => d.centeredMeasurement hj X t i z -
      Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) a)
    (hf : Measurable fun z => (d.exactView hj hp).cellMean (ℓ₀) t (d.rowRoot hj.le X z) i)
    (hd : |d.cellProbe hj t i (d.projectedShift hj.le X)| ≤ δ) :
    Bill ((ν₀).restrict ((h₀).safe (level s N θ (j+1)))) (fun z =>
      (d.exactView hj hp).cellMean (ℓ₀) t (d.rowRoot hj.le X z) i -
        Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (a+δ) := by
  have hl : Bound ν₀ 128 (fun _ => d.cellProbe hj t i (d.projectedShift hj.le X)) δ :=
    .constant (by rwa [Real.norm_eq_abs])
  have h₂ := hq.add hl (by decide)
  have h₃ := h₂.mono_measure (Measure.restrict_le_self (s:=((h₀).safe (level s N θ (j+1)))))
  have ht : Measurable (d.rowValue hj X t i) :=
    (((d.motion (k:=j+1) hj X).measures.realize W
      ((d.pairs (k:=j+1) hj).stencil (endLevel))).tested (d.rowTag hj i)).comp
      (measurable_const.prodMk measurable_id)
  have h₃' := h₃.upper
  simp only [Nat.cast_ofNat] at h₃'
  refine ⟨h₃.pos,hf.sub (measurable_const.mul ht),le_trans ?_ h₃'⟩
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem ((h₀).safe_meas
    (s.scheduled d.fit d.small (show j+1 ≤ endIndex from hj)).bound)] with z hz
  have hz' := Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr) hz
  rw [←d.cellProbe_apply hj hp t i,d.root_on_safe hj X t i z hz']
  abel

theorem row_installment (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hr : Regime C N θ) (X : TangentV) (t : UnitTorus) (i : C₁)
    (hq : Bound ν₀ 128 (fun z => d.centeredMeasurement hj X t i z -
      Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) a)
    (hf : Measurable fun z => (d.exactView hj hp).cellMean (ℓ₀) t (d.readRoot hj.le X z) i)
    (hd : |d.cellProbe hj t i (d.projectedShift hj.le X)| ≤ δ) :
    Bill ((ν₀).restrict ((h₀).safe (level s N θ (j+1)))) (fun z =>
      (d.exactView hj hp).cellMean (ℓ₀) t (d.readRoot hj.le X z) i -
        Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (a+δ) := by
  have hl : Bound ν₀ 128 (fun _ => d.cellProbe hj t i (d.projectedShift hj.le X)) δ :=
    .constant (by rwa [Real.norm_eq_abs])
  have h₂ := hq.add hl (by decide)
  have h₃ := h₂.mono_measure (Measure.restrict_le_self (s:=((h₀).safe (level s N θ (j+1)))))
  have ht : Measurable (d.rowValue hj X t i) :=
    (((d.motion (k:=j+1) hj X).measures.realize W
      ((d.pairs (k:=j+1) hj).stencil (endLevel))).tested (d.rowTag hj i)).comp
      (measurable_const.prodMk measurable_id)
  have h₃' := h₃.upper
  simp only [Nat.cast_ofNat] at h₃'
  refine ⟨h₃.pos,hf.sub (measurable_const.mul ht),le_trans ?_ h₃'⟩
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem ((h₀).safe_meas
    (s.scheduled d.fit d.small (show j+1 ≤ endIndex from hj)).bound),d.readRoot_eq hj hr X] with z hz hy
  have hz' := Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr) hz
  rw [hy,←d.cellProbe_apply hj hp t i,d.root_on_safe hj X t i z hz']
  abel

theorem payment (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hr : Regime C N θ) (hb : d.RowBudget) (X : TangentV) (t : UnitTorus) (i : C₁)
    (hq : d.RowDeviation hj X t i a b S)
    (hf : Measurable fun z => (d.exactView hj hp).cellMean (ℓ₀) t (d.rowRoot hj.le X z) i)
    (hd : |d.cellProbe hj t i (d.projectedShift hj.le X)| ≤ δ) :
    Bill ((ν₀).restrict ((h₀).safe (level s N θ (j+1)))) (fun z =>
      (d.exactView hj hp).cellMean (ℓ₀) t (d.rowRoot hj.le X z) i -
        Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (a+b+b+δ) := by
  exact d.row_payment hj hp hr X t i (d.window_cancel hj hb X t i hq) hf hd

end Board
end Gauge
end Critical.Shield.Method.Vary
