import PaperAlignment.EarlierNearActual

/-! Payment of the local direction bill in units of the paper's height. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance iEarlierNearPaidMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearPaidBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))



local notation "Q₀" => allowance N θ



open Room Even

def motionPayment (X : TangentV) (H : ℝ) (j : ℕ) (r : ℝ) :=
  (2*(r/rad j+2)+1)^2 * ((Q₀)^6*((N^θ)⁻¹*(2*d.paperMajor X H j)/w.2.1.2.1))

def MotionPaid (hj : j < endIndex) (X : TangentV) (H : ℝ) : Prop :=
  ∀ {r : ℝ}, 0 < r → ∀ (b : Seed.Cover r) (i : Fin b.n),
    Bound ν₀ 128 (fun z => crudeCell b i (d.annularVelocity hj X z)) (d.motionPayment X H j r)

theorem earlier_motion_paid (hj : j < endIndex)
    (hret : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hH : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ Q₀)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hcol : colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hg : 0 < w.2.1.2.1) (hd : w.2.1.2.1/4 ≤ |d.rowDen hj|) :
    d.MotionPaid hj X H := by
  letI := d.slice_pos hj
  let Z := Real.exp (-A)*H
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hv' : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*Z := by
    unfold Z
    rw [←mul_assoc,←Real.exp_add]
    exact hv.trans (le_mul_of_one_le_left hH (Real.one_le_exp_iff.mpr (by linarith only [s.pos])))
  have hgen := d.genuine hret hs hj hn hZ hv' hq hw
  have hN := zero_lt_one.trans d.fit.positive
  have hR : 0 ≤ (load₀).D j X + reserve N Z/2 := by
    have := (d.reading_nonnegative X j hj.le).1
    unfold reserve
    positivity
  have h₁ := d.floor_le_paperMajor hj.le X hH hl
  have hP : (load₀).D j X + reserve N Z/2 ≤ 2*d.paperMajor X H j := by
    have hf : reserve N Z ≤ Z := by
      unfold reserve
      rw [←Real.rpow_add hN]
      linarith only [hZ,mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos d.fit.positive.le
          (show (1/5000:ℝ)+(-1/8:ℝ) ≤ 0 by norm_num)) hZ]
    rw [d.reading_charge _ hj.le]
    change Z ≤ _ at h₁
    linarith only [hf,h₁,hZ,d.charge_le_paperMajor hj.le X hH]
  have hpos := d.fit.pos hj.le
  have hr : rad j ≤ (σ₁)/4 := by
    rw [←inv_order hj,←one_div,div_right_comm (c₁*Real.log N)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [hl,mul_nonneg (abs_nonneg M) (zero_le_one.trans hq.scale)]
  have hu : rad j ≤ 1 := hr.trans (by linarith only [hc.small])
  intro r h b i
  refine (d.earlier_motion_cell hj hgen hq.scale hc hcol hg hR hd hr hpos hu h b i).mono ?_
  unfold motionPayment
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) hg.le)
    (by positivity)) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary