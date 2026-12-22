import Critical.AnnulusFreeRead
import Critical.AnnulusFreeCurrent
import Critical.AnnulusFreeLocate
import Critical.AnnulusFreeSlices

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass
open scoped ENNReal FixedMass InnerProductSpace
local instance whirlRecenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlRecenterVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem View.cellMean_sub {n : ℕ} {N θ : ℝ} (v : View n N θ) (ℓ : ℝ)
    (x : UnitTorus) (T U : UnitTorusOperator) (i : Cell n) :
    v.cellMean ℓ x (T-U) i = v.cellMean ℓ x T i - v.cellMean ℓ x U i := by
  have hh (S : UnitTorusOperator) := ((v.localValue_cont x S i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
    (μ:=(volume : Measure UnitTorus).prod (volume : Measure UnitTorus))).integrableOn
    (s:=patch (1/(n:ℝ)) ℓ 0)
  rw [View.cellMean,View.cellMean,View.cellMean,←integral_sub (hh T) (hh U)]
  simp only [View.localValue,View.kernel,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,Complex.sub_re,mul_sub,Pi.sub_apply]

end Critical.Tangent.FreeSum
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlValuationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularWhirlValuationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlValuationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N

def biasRead (hj : j < endIndex) (X : TangentV) :=
  (∫ b, d.current hj.le hj.le X b ∂ν₀) - Reading.projected (d.seedEntry hj.le X)

theorem row_centering (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (X : TangentV) (t : UnitTorus) (i : C₁) (z : ℕ → Ω) :
    let v := d.exactView hj hp
    v.cellMean (ℓ₀) t (d.rowRoot hj.le X z) i - d.reading hj X (tile t i) z =
      v.cellMean (ℓ₀) t (d.biasRead hj X) i := by
  intro v
  rw [←d.locations hj hp X t i, rowRoot,biasRead,v.cellMean_sub,v.cellMean_sub,v.cellMean_sub]
  abel

theorem cell_receipt (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (X : TangentV) (t : UnitTorus) (i : C₁) {a b e δ : ℝ} {S : Set (ℕ → Ω)}
    (hs : MeasurableSet S) (hu : d.good ⊆ ((h₀).safe (level s N θ (j+1))))
    (hf : Measurable fun z => (d.exactView hj hp).cellMean (ℓ₀) t (d.rowRoot hj.le X z) i) :
    let v := d.exactView hj hp
    let F := ((h₀).safe (level s N θ (j+1))).indicator fun z => v.cellMean (ℓ₀) t (d.rowRoot hj.le X z) i
    Integrable F ν₀ →
    (∀ᵐ z ∂ν₀, z ∉ S → z ∈ d.good ∧ |F z| ≤ Real.exp (10*A)*(Shot.factor A (r₀) w.2.1.2.1 X)) →
    Bound (Twin.law (ν₀) (d.localRead_le hj t i)) 128 (fun p => F p.1-F p.2) a →
    Bound ((ν₀).restrict S) 128 F b →
    |v.cellMean (ℓ₀) t (d.biasRead hj X) i| ≤ e →
    |∫ z, F z ∂ν₀| ≤ δ →
    Bill ((ν₀).restrict ((h₀).safe (level s N θ (j+1)))) (fun z =>
      v.cellMean (ℓ₀) t (d.rowRoot hj.le X z) i-(Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z)
      (a+(e+(b+b))+(δ+(e+(b+b)))) := by
  intro v F hi hm ha hb he hd
  let G := fun z => v.cellMean (ℓ₀) t (d.rowRoot hj.le X z) i
  have hl : Bound ν₀ 128 (fun _ => v.cellMean (ℓ₀) t (d.biasRead hj X) i) e :=
    .constant (by rwa [Real.norm_eq_abs])
  have he' : (fun _ => v.cellMean (ℓ₀) t (d.biasRead hj X) i) =ᵐ[(ν₀).restrict d.good]
      (fun z => F z-d.reading hj X (tile t i) z) := by
    filter_upwards [ae_restrict_mem d.measured] with z hz
    rw [show F z = G z from Set.indicator_of_mem (hu hz) _]
    exact (d.row_centering hj hp X t i z).symm
  have h₁ := hl.mono_measure (Measure.restrict_le_self (s:=d.good))
  have h₂ := d.read_window (X:=X) hj t i hs hi hm ha hb (e:=e)
    ⟨h₁.pos,h₁.measured.congr he',(eLpNorm_congr_ae he').symm.le.trans h₁.upper⟩ hd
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
  simp only [F,Set.indicator_of_mem hz]

end Board
end Gauge
end Critical.Shield.Method.Vary
