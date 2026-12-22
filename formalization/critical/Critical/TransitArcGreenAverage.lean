import Critical.TransitArcGreenOffsets
import Critical.TransitArcGreenOldReport
import Critical.TransitArcGreenReal
import Critical.AnnulusFreeMaterialLp
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenAverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
open Even
variable {κ Y : ℝ}

local instance arcGreenAverageVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem green_average [NeZero (ord)] (hj : j < endIndex) (hr : Regime C N θ)
    {v : View (ord) N θ} (hv : v.old = (d.site hj.le).S) (p : PT) (hH : 0 ≤ H)
    (hy : ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ i : C₁, dist p.1 (tile t i) < (1/(ord:ℝ))/2 →
      Bound (ν₀) 128 (fun z => v.greenForm p (d.rowTest hj.le z (d.stepDirection hj X z t))) H) :
    Bound (d.pointLaw (j+1)) 128
      (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p)
      ((load₀).D j X + H) := by
  let L := v.greenForm p
  let F := fun t z => L (d.rowTest hj.le z (d.stepDirection hj X z t))
  have hs : StronglyMeasurable (fun u : UnitTorus × (ℕ → Ω) => d.stepDirection hj X u.2 u.1) :=
    (d.twist_meas hj X).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)
  have hm : Measurable (Function.uncurry F) := by
    have hu : StronglyMeasurable (fun u : UnitTorus × (ℕ → Ω) =>
        d.rowTest hj.le u.2 (d.stepDirection hj X u.2 u.1)) :=
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (((d.rowTest_regular hj.le).1.comp_measurable measurable_snd).prodMk hs)
    exact (L.continuous.comp_stronglyMeasurable hu).measurable
  have ha : ∀ᵐ t ∂(volume : Measure UnitTorus), eLpNorm (F t) 128 (ν₀) ≤ ENNReal.ofReal H := by
    filter_upwards [cells_at (n:=ord) p.1,hy] with t ht hy'
    obtain ⟨i,hi⟩ := ht
    simpa only [Nat.cast_ofNat] using (hy' i hi).upper
  have hh := average_bill_ae hm hH ha
  have he : Bound (ν₀) 128 (fun z => ∫ t, F t z) H :=
    ⟨hh.nn,hh.meas.aestronglyMeasurable,by simpa only [Nat.cast_ofNat] using hh.bound⟩
  have hs' : d.pointLaw (j+1) ≤ ν₀ := Measure.restrict_le_self
  refine d.old_report_bound hj hr X p ⟨_,(he.mono_measure hs').norm,?_⟩
  filter_upwards [d.green_integral hj hr X hv p] with z hz
  rw [hz,Complex.norm_real]

end Board
end Gauge
end Critical.Shield.Method.Vary
