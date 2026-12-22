import Critical.AnnulusFreeRareMove
import PaperAlignment.PowerLensExact
import PaperAlignment.PowerLensLedger

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensRegisteredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
set_option Elab.async false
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




local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)


local instance lensRegisteredVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

open FreeSum
local notation "c₁" => 256*(1+|M|)

variable {δ : ℝ}

def LensRegistered (X : TangentV) (j : ℕ) (g H C : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N θ (GreenSum.roomCost β)) (hj : j < endIndex) (x : PT),
    letI := d.slice_pos hj
    let v := d.exactView hj hp
    ∀ ℒ : Lens v, FreeSum.LensChecks (OffBall.regions W).completed C ((load₀).D j X + reserve N H/2) g (d.rowDen hj) (-(load₀).b j X)
      (reserve N H/2) (Shot.factor A (r₀) w.2.1.2.1 X) (d.slice_order hj)
      ℒ x (d.rowValue hj X) (d.rowNoise hj) (d.rowBasis hj) (d.rowGradient hj X)
      (d.readRoot hj.le X) (d.rowTest hj.le) ((h₀).safe (level s N θ (j+1)))

variable {d}

theorem LensRegistered.bound (u : d.LensRegistered X j g H C)
    {M' : ℝ} (hp : SamplingBudget β N θ C) (hm : 0 ≤ H) (hrg : Regime M' N θ)
    (hj : j < endIndex) (x : PT) (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 4 ≤ δ*N^θ) :
    eLpNorm (d.weightedShort hδ hj X x) 128 (d.pointLaw (j+1)) ≤
      ENNReal.ofReal (d.propagationCost X j g + reserve N H) := by
  letI := d.slice_pos hj
  let b := hp.kernel.2
  let v := d.exactView hj b
  let ℒ := d.exactLens hj b hδ hu hs
  have hy := u b hj x ℒ
  have hv := ((ℒ.touch x).continuous.comp_aestronglyMeasurable
    (d.rowSample_meas hj hrg X)).norm.aemeasurable
  have hd : d.rowDen hj ≠ 0 :=
    abs_pos.mp ((Real.exp_pos _).trans_le
      ((s.scheduled d.fit d.small hj.le).denominator_lower h₀))
  have hn := hp.shifted.1
  have hres : 0 ≤ reserve N H := by unfold reserve; positivity
  have hr := add_nonneg (d.reading_nonnegative X j hj.le).1 (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2))
  have hc := hy.test hp.price hp.size hp.shifted (hp.kernel.1 (d.slice_order hj)) hr hd
    (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (d.slice_order hj) k y)
    (ae_restrict_of_ae (d.direction_integrable hj X)) hv
  have hh : (N^θ)^(1/8:ℝ) * (N^θ)⁻¹ ≤ 1 := by
    have hb : 1 ≤ N^θ := by linarith only [b.separated]
    rw [← div_eq_mul_inv,div_le_one (zero_lt_one.trans_le hb)]
    exact (Real.rpow_le_rpow_of_exponent_le hb (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have he := mul_le_mul_of_nonneg_right hh hres
  refine le_trans (eLpNorm_congr_ae ?_).le (hc.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [d.weighted_eq hj b hδ hu hs X x]
    filter_upwards [ae_restrict_of_ae (d.current_integral hj X),d.readRoot_eq hj hrg X] with z hz hy
    change ℒ.touch x (d.remainingKernel hj X z) =
      ℒ.touch x (d.readRoot hj.le X z + ∫ t, d.rowTest hj.le z (d.stepDirection hj X z t))
    rw [hy,← hz] <;> rfl
  · rw [abs_neg]
    unfold propagationCost
    linarith only [he]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
