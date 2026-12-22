import Critical.AnnulusFreeClippedPrice
import Critical.AnnulusFreePointPractice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointClippedSlicesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusFreePointClippedSlicesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointClippedSlicesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




open scoped ProbabilityTheory

theorem uncut_cells [NeZero (ord)] (hj : j < endIndex)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hr : Regime C N θ) (hmv : MovingProbes m)
    (hn : 64 ≤ N) (hh : 0 ≤ H)
    (ht : θ ≤ 1/100000000) (hq : Shortage N θ M) (hQ : 4096 ≤ allowance N θ)
    (hb : d.RowBudget) (hm : d.Retention) (ha : d.SafeCost)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (he : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hu : (d.exactView hj hp).envelope ≤ 8*N^(1/1000:ℝ)) (t : UnitTorus)
    (hs : ∀ i : C₁, d.SavedPair hj X t i (N^(-1/7:ℝ)*H))
    (hw : ∀ i : C₁, d.clip_test hj X t i) :
    let v := d.exactView hj hp
    let R := (load₀).D j X + reserve N H/2
    let G := d.uncutRead hj X t
    Row (OffBall.regions W).completed t (256*(1+|M|)*Real.log N/(ord:ℝ))
      (allowance N θ*R/8) G ∧
    (∀ i, eLpNorm (fun z => G i z -
        Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) 2 (ν₀) ≤
          ENNReal.ofReal ((N^θ)⁻¹*R)) ∧
    (∀ i, Bill (d.pointLaw (j+1)) (fun z =>
      v.cellMean (ℓ₀) t (d.readRoot hj.le X z) i - G i z)
      (((reserve N H/2)/(2+4*v.envelope))/8)) := by
  intro v R G
  have hi (i : C₁) :=
    d.clipped_price hj t i hb hm ha hhi hf hn hq ht hQ he (hs i) (hw i)
  have hG (i) : Measurable[d.localRead hj t i] (G i) := stronglyMeasurable_condExp.measurable
  have hG' (i) : Measurable (G i) := (hG i).mono (d.localRead_le hj t i) le_rfl
  refine ⟨⟨(hi 0).1.pos,⟨hG',?_,?_,?_⟩,?_⟩,?_,?_⟩
  · intro i
    exact (integral_condExp (d.localRead_le hj t i)).trans
      (d.row_direction_zero hj.le X hb (d.cellProbe hj t i)).2
  · intro i
    simpa only [Nat.cast_ofNat] using (hi i).1.mem
  · intro i
    simpa only [cost,Nat.cast_ofNat] using ENNReal.toReal_le_of_le_ofReal (hi i).1.pos (hi i).1.upper
  · intro i
    refine (hG i).mono (d.localRead_inside hj t i ?_) le_rfl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlog := zero_le_one.trans hq.scale
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg M,le_abs_self M]) hlog
  · intro i
    simpa only [Nat.cast_ofNat] using (hi i).2.2.upper
  · intro i
    have hc := d.point_residue hj hr X (d.projectedShift_eq hmv hj.le X)
      (d.cellProbe hj t i) (G i) (hG' i) (hi i).2.1
    simp_rw [d.cellProbe_apply hj hp t i] at hc
    exact hc.mono ((point_receiver hn hh ht hQ v.envelope_nn hu).trans
      (by have he' := v.envelope_nn; have hn' := zero_lt_one.trans_le hq.large
          have hr' : 0 ≤ (reserve N H/2)/(2+4*v.envelope) := by unfold reserve; positivity
          linarith only [hr']))

end Board
end Gauge
end Critical.Shield.Method.Vary
