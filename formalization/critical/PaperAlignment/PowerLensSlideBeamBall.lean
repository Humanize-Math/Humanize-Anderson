import Critical.AnnulusFreeMotionShift
import PaperAlignment.PowerLensSlideBeamPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamBallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3900000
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

local instance slideBeamBallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamBallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}

theorem beam_strong (hj : j < endIndex) (X : TangentV) :
    StronglyMeasurable (fun z : UnitTorus × (ℕ → Ω) => d.stepDirection hj X z.2 z.1) :=
  stronglyMeasurable_const.smul (d.twist_meas hj X)

theorem beam_step (hj : j < endIndex) [NeZero (ord)]
    (hD : 0 ≤ L) (hsig : ∀ p : PT, eLpNorm (d.sourceEntry hj X p) (RealOrder.order dP) ν₀ ≤ ENNReal.ofReal L)
    (hl : 1 ≤ Real.log N) (hc : Clearance N θ (c₁) (ord) (L₁))
    (hg : 0 < g) (hd : g/4 ≤ |d.rowDen hj|) (t x : UnitTorus) :
    MomentBound ν₀ dP (fun z => beams ((endLevel)+1) x (rad j) (d.stepDirection hj X z t))
      (realPowerLog dP N M*((N^θ)⁻¹*L/g)) := by
  let R := (σ₁)
  let I := footprint (ord) R x t
  have hnn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos (ord)
  have hW : R ≤ (FreeSum.depth N (c₁):ℝ)/(ord:ℝ) :=
    (show R ≤ 2*R by linarith only [show 0 < R from hc.width]).trans hc.distance
  have hc' := d.beam_envelope hj hD hsig hl hc hg hd t I (footprint_card hW)
  have ht : rad j ≤ R/4 := by
    unfold R
    rw [← inv_order hj,← one_div,div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hnn.le
    linarith only [hl,mul_nonneg (abs_nonneg M) (zero_le_one.trans hl)]
  have he (k : C₁) : ‖d.rowBasis hj t k‖ ≤ 1 :=
    (test_one (endLevel) (FreeSum.tile t k) (inv_pos.mpr hnn)).le
  refine ⟨hc'.nn,?_,?_⟩
  · have hm := (d.beam_strong hj X).comp_measurable
      (show Measurable (fun z : ℕ → Ω => (t,z)) from measurable_const.prodMk measurable_id)
    exact ((beams ((endLevel)+1) x (rad j)).continuous.comp_stronglyMeasurable hm).aestronglyMeasurable
  refine (eLpNorm_mono_ae ?_).trans hc'.bound
  filter_upwards [d.beams_primitive hj X t hl] with z hp
  rw [stepDirection,twist,←whirl_scale,Real.norm_eq_abs]
  exact (whirl_footprint (d.slice_order hj)
    (fun i z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z)
    (d.rowNoise hj t) (d.rowBasis hj t)
    (fun i z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z)
    (d.rowDen hj) z x hc.width.le ht he (d.beams_basis hj t hl) hp).trans (le_abs_self _)

theorem beam_integral (hj : j < endIndex)
    (hD : 0 ≤ L) (hsig : ∀ p : PT, eLpNorm (d.sourceEntry hj X p) (RealOrder.order dP) ν₀ ≤ ENNReal.ofReal L)
    (hl : 1 ≤ Real.log N) (hc : Clearance N θ (c₁) (ord) (L₁))
    (hg : 0 < g) (hd : g/4 ≤ |d.rowDen hj|) (x : UnitTorus) :
    let V := realPowerConstant dP M * (1+Real.log N)^10 * (L/(g*N^θ))
    let T := beams ((endLevel)+1) x (rad j)
    (∀ t, MomentBound ν₀ dP (fun z => T (d.stepDirection hj X z t)) V) ∧
       MomentBound ν₀ dP (fun z => T (∫ t, d.stepDirection hj X z t)) V := by
  intro V T
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  letI := d.slice_pos hj
  have hn := hc.positive
  have hf : realPowerLog dP N M*((N^θ)⁻¹*L/g) ≤ V := by
    refine (mul_le_mul_of_nonneg_right (realPowerLog_le dP hl M) (by positivity : 0 ≤ (N^θ)⁻¹*L/g)).trans_eq ?_
    unfold V
    congr 1
    field_simp
    exact Or.inl (mul_comm _ _)
  have hp := fun t => (d.beam_step hj hD hsig hl hc hg hd t x).mono hf
  exact ⟨hp,real_projected_average (hp x).pos (fun t z => d.stepDirection hj X z t)
    T (d.beam_strong hj X) (d.direction_integrable hj X) hp⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
