import Critical.AnnulusFreePointResidue
import Critical.AnnulusFreePointRoom
import Critical.AnnulusFreePointSquare
import Critical.AnnulusFreeTwinFields

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointPracticeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusFreePointPracticeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointPracticeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




open scoped ProbabilityTheory

theorem point_fields [NeZero (ord)] (hj : j < endIndex)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hr : Regime C N θ) (hmv : MovingProbes m)
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hM : 1 ≤ M)
    (ht : θ ≤ 1/100000000) (hq : Shortage N θ M) (hQ : 4096 ≤ allowance N θ)
    (hb : d.RowBudget) (hm : d.Retention)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (he : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hs : d.NearReports hj X H)
    (hu : (d.exactView hj hp).envelope ≤ 8*N^(1/1000:ℝ)) (t : UnitTorus) :
    let v := d.exactView hj hp
    Fields (OffBall.regions W) t (256*(1+|M|)*Real.log N/(ord:ℝ))
      (allowance N θ*((load₀).D j X + reserve N H/2)/8)
      ((h₀).safe (level s N θ (j+1))) v (ℓ₀)
      ((reserve N H/2)/(2+4*v.envelope)) (d.readRoot hj.le X) := by
  intro v p hp'
  have hold : v.old = (1/(ord:ℝ))^2 := by
    change (d.site hj.le).S = _
    rw [d.site_time,one_div,inv_order hj]
  let L (i : C₁) := v.pointForm (ℓ₀) t i p
  let F (i : C₁) := fun z => L i (d.rowDirection hj.le X z)
  let G (i : C₁) := (ν₀)[F i | d.localRead hj t i]
  let b := N^(-1/7:ℝ)*H
  let D := (load₀).D j X
  have hb₁ : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hq.large) _) hh
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hd : 0 ≤ D := (d.reading_nonnegative X j hj.le).1
  have hB := point_room hq hQ hd hh
  have hG (i) : Measurable[d.localRead hj t i] (G i) := stronglyMeasurable_condExp.measurable
  have hG' (i) : Measurable (G i) := (hG i).mono (d.localRead_le hj t i) le_rfl
  have hi (i : C₁) : Bound ν₀ 128 (G i) (2*(cellPrice N M*D+b)) ∧
      Bound ν₀ 128 (fun z => F i z - G i z) (3*b) := by
    have hpt := View.point_near (n:=ord)
      (by exact_mod_cast NeZero.pos (ord)) (one_le_mul_of_one_le_of_one_le hM hq.scale)
      t i p hp'
    rw [one_div,inv_order hj] at hpt
    refine d.point_clamp hj t i (View.baseAt t i p) (L i) ?_ ?_ ht hq hh hs
      hpt.1 hpt.2 hb hm hhi hf hn he
    · exact v.point_report hold (ℓ₀) t i p
    · exact v.point_size hold (ℓ₀) t i p
  refine ⟨G,⟨(by positivity : 0 ≤ 2*(cellPrice N M*D+b)).trans hB,
    ⟨hG',?_,?_,?_⟩,?_⟩,?_⟩
  · intro i
    exact (integral_condExp (d.localRead_le hj t i)).trans
      (d.row_direction_zero hj.le X hb (L i)).2
  · intro i
    simpa only [Nat.cast_ofNat] using (hi i).1.mem
  · intro i
    refine le_trans ?_ hB
    simpa only [cost,Nat.cast_ofNat] using ENNReal.toReal_le_of_le_ofReal (hi i).1.pos (hi i).1.upper
  · intro i
    refine (hG i).mono (d.localRead_inside hj t i ?_) le_rfl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlog := zero_le_one.trans hq.scale
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hM,le_abs_self M]) hlog
  · intro i
    exact (d.point_residue hj hr X (d.projectedShift_eq hmv hj.le X) (L i) (G i) (hG' i)
      (hi i).2).mono (point_receiver hn hh ht hQ v.envelope_nn hu)

end Board
end Gauge
end Critical.Shield.Method.Vary
