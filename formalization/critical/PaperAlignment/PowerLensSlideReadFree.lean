import PaperAlignment.PowerLensSlideReadCurrent
import PaperAlignment.PowerLensSlideReadShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamReadFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000
set_option maxRecDepth 1700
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

local instance slideBeamReadFreeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamReadFreeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}

variable [HeatRatio]

def beamMoved (hj : j < endIndex) (X : TangentV) (z : ℕ → Ω) :=
  Reading.carry (d.site (j:=j+1) hj) (d.site hj.le) (d.current hj.le hj X z)

def beamFree (hj : j < endIndex) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  let a := d.site (j:=j+1) hj
  a.inversePoint (((a.base^2:ℝ):ℂ) • d.beamMoved hj X z) x

def beamCentered (hj : j < endIndex) (X : TangentV) :=
  (d.site (j:=j+1) hj).beamShift ν₀ (d.beamMoved hj X)

theorem beam_short_shift (hj : j < endIndex) (X : TangentV) (x : PT) :
    (d.site (j:=j+1) hj).shortShift ν₀ (d.beamMoved hj X) x =
      d.shortCentered (half_pos heatRatio_pos) hj X x := by
  funext z
  unfold Contact.shortShift shortCentered shortSample beamMoved
  rfl

theorem beam_free_center {D L σ : ℝ} (hd : Contact.ProbePrice D)
    (hA : 200*Real.pi ≤ A) (hj : j < endIndex) (hσ : 0 < σ)
    (ht : d.ShortPointOrders hσ X 128 H)
    (hc : ∀ x, Bound ν₀ 128 (d.shortCentered (half_pos heatRatio_pos) hj X x) L) (x : PT) :
    Bound ν₀ 128 (d.beamCentered hj X x) (D^2*L) := by
  let a := d.site (j:=j+1) hj
  have hr : 0 < rad (j+1) := d.fit.pos hj
  have hh := (Real.log_le_iff_le_exp hr).mp (d.radius_upper hj)
  have hu : rad (j+1) ≤ 1 := hh.trans (Real.exp_le_one_iff.mpr (by linarith only [s.pos]))
  have hπ : 2*Real.pi*rad (j+1) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [hA,Real.add_one_le_exp (A/100)]
  have hs : a.S = (rad (j+1))^2 := d.site_time hj
  have hV : Integrable (d.beamMoved hj X) ν₀ := d.carry_integrable_beam hσ hj ht
  have he (y : PT) : Bound ν₀ 128 (a.shortShift ν₀ (d.beamMoved hj X) y) L := by
    unfold a
    rw [d.beam_short_shift]
    exact hc y
  exact a.shift_price (V:=d.beamMoved hj X) (μ:=ν₀) (L:=L)
    hd hr hu hπ hs (h₀).cube rfl hV he x

omit [StandardBorelSpace Ω] [Nonempty Ω] [HeatRatio] in
theorem beam_free_error {D L C : ℝ} (hN : 0 < N) (hg : 4*D^2 ≤ N) (hh : 0 ≤ H) :
    D^2*(C+N^(-(L+1))*(4*H)) ≤ D^2*C+N^(-L)*H := by
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [show -(L+1) = -L-1 by ring,Real.rpow_sub hN,Real.rpow_one]
  refine le_trans (b:=(N^(-L)*H)*(4*D^2/N)) (le_of_eq ?_)
    (mul_le_of_le_one_right (by positivity) ((div_le_one hN).mpr hg))
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
end


