import Critical.AnnulusFreeCondition
import Critical.AnnulusFreeRecall
import Critical.AnnulusFreeClipped
import Critical.AnnulusFreeConcrete

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlRecoveryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularWhirlRecoverySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlRecoveryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

def localTape (hj : j < endIndex) (t : UnitTorus) (i : C₁) :=
  Raw.localField W ((h₀).channels (endLevel))
    (((d.pairs (k:=j+1) hj).stencil (endLevel)).region (d.rowTag hj i) t)

def localRead (hj : j < endIndex) (t : UnitTorus) (i : C₁) :=
  MeasurableSpace.comap (d.localTape hj t i) inferInstance

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem localRead_le (hj : j < endIndex) (t : UnitTorus) (i : C₁) :
    d.localRead hj t i ≤ (inferInstance : MeasurableSpace (ℕ → Ω)) :=
  (Raw.local_test W ((h₀).channels (endLevel))
    (((d.pairs (k:=j+1) hj).stencil (endLevel)).region (d.rowTag hj i) t)).measured.comap_le

theorem row_conditional (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) :
    let G := (d.walk X (j+1) j).read (tile t i)
    d.rowValue hj X t i =ᵐ[ν₀] fun z => ((ν₀)[G|d.localRead hj t i]) z - ∫ b, G b ∂ν₀ := by
  intro G
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := scan (d.walk X (j+1)) N θ (j+1)
  exact a.read_conditional W ((h₀).channels (endLevel)) S (d.rowTag hj i) t


theorem read_window (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    {F : (ℕ → Ω) → ℝ} {a b e δ : ℝ} {S : Set (ℕ → Ω)} (hs : MeasurableSet S)
    (hf : Integrable F ν₀)
    (hm : ∀ᵐ z ∂ν₀, z ∉ S → z ∈ d.good ∧ |F z| ≤ Real.exp (10*A)*(Shot.factor A (r₀) w.2.1.2.1 X))
    (ha : Bound (Twin.law (ν₀) (d.localRead_le hj t i)) 128 (fun p => F p.1-F p.2) a)
    (hb : Bound ((ν₀).restrict S) 128 F b)
    (he : Bound ((ν₀).restrict d.good) 128 (fun z => F z-d.reading hj X (tile t i) z) e)
    (hd : |∫ z, F z ∂ν₀| ≤ δ) :
    Bound ν₀ 128 (fun z => F z-(Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z) (a+(e+(b+b))+(δ+(e+(b+b)))) := by
  let T := d.walk X (j+1) j
  have hg : Measurable (T.read (tile t i)) :=
    T.measured.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (T.read (tile t i)) (ν₀) :=
    (integrable_const (Real.exp (10*A))).mono' hg.aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using T.bound (tile t i) z)
  have hclip := Shot.clipped_readout (a:=A) (by decide : (128:ℕ) ≠ 0)
    (Shot.factor_pos A (r₀) w.2.1.2.1 X) d.measured hs hf.1 hg
    ((d.row_formula (k:=j+1) hj X (Nat.lt_succ_self j)).mono fun _ hz => hz (tile t i))
    hm hb he
  exact Twin.projected_readout (d.localRead_le hj t i) (by decide)
    (d.row_conditional hj X t i) hf hi ha hclip hd

end Board
end Gauge
end Critical.Shield.Method.Vary
