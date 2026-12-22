import Critical.TransitArcGreenForm
import Critical.AnnulusFreeRowReal
import Critical.AnnulusFreeGradientPanel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenRealFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

omit [Nonempty Ω] [StandardBorelSpace Ω] in
private theorem real_row {U T : Op} (h : PreservesReal (U+T)) (h' : PreservesReal U) :
    PreservesReal T := by
  intro f
  have hh := h f
  rw [ContinuousLinearMap.add_apply,map_add,h' f,ContinuousLinearMap.add_apply] at hh
  exact add_left_cancel hh

omit [Nonempty Ω] [StandardBorelSpace Ω] in
private theorem real_green {n : ℕ} (v : View n N θ)
    (hv : v.old = (1/(n:ℝ))^2) {t : ℝ} (ht : 0 < t) (he : v.old = t)
    (p : PT) (T : Op) (hT : PreservesReal T) :
    (v.greenForm p T : ℂ) = Reading.report ht T p := by
  subst t
  have hf : ((v.kernel T p).re:ℂ) = v.kernel T p :=
    physicalHeatSmoothedKernel_real_of_conjugation _ T hT p.1 p.2
  rw [View.greenForm_apply,Complex.ofReal_mul,hf,Reading.report,
    show v.old^3 = (1/(n:ℝ))^6 by rw [hv];ring]
  rfl

theorem green_integral (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV)
    {v : View (ord) N θ} (hv : v.old = (d.site hj.le).S) (p : PT) :
    ∀ᵐ z ∂d.pointLaw (j+1), Reading.report (d.site hj.le).positive
      (d.current (k:=j+1) hj.le hj X z - d.current hj.le hj.le X z) p =
      ((∫ t, v.greenForm p (d.rowTest hj.le z (d.stepDirection hj X z t)) : ℝ) : ℂ) := by
  have hold : v.old = (1/(ord:ℝ))^2 := by rw [hv,d.site_time,one_div,inv_order hj]
  filter_upwards [d.row_real hj hr X,ae_restrict_of_ae (d.increment hj X),
    ae_restrict_of_ae (d.direction_integrable hj X)] with z hz hi he
  let V := ∫ t, d.stepDirection hj X z t
  have hh := hz 0
  rw [map_zero,add_zero] at hh
  have hT := real_row (hz V) hh
  have hh' : d.rowTest hj.le z V =
      d.current (k:=j+1) hj.le hj X z - d.current hj.le hj.le X z := by
    rw [d.free_row_difference,hi]
    rfl
  have hu : (∫ t, v.greenForm p (d.rowTest hj.le z (d.stepDirection hj X z t))) =
      v.greenForm p (d.rowTest hj.le z V) :=
    ((v.greenForm p).comp (d.rowTest hj.le z)).integral_comp_comm he
  rw [hu,real_green v hold _ hv _ _ hT,hh']

end Board
end Gauge
end Critical.Shield.Method.Vary
