import PaperAlignment.CrudeComplete
import Critical.AnnulusFreeCurrent

/-! Integrated noise motions in their true direction space. The
restriction to a cell is any linear contraction of that space. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeMotionsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)

def completeNoise (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) : D₀ :=
  scaling w A (r₀) X • (d.motion hk X).perturb.average volume z

theorem completeNoise_increment (hj : j < endIndex) (X : TangentV) :
    (fun z => d.completeNoise (k:=j+1) hj X z - d.completeNoise hj.le X z) =ᵐ[ν₀]
       fun z => ∫ t, d.stepDirection hj X z t := by
  filter_upwards [d.whirl_average hj X] with z hz
  change _ - _ = ∫ t, scaling w A (r₀) X • d.twist hj X z t
  rw [completeNoise,completeNoise,←smul_sub,hz,integral_smul]

theorem completeNoise_bound (hp : 0 < p) (hk : k ≤ endIndex) (X : TangentV)
    (hg : annularGain A p ≤ Real.exp (13*A))
    (hs : scaling w A (r₀) X ≤ Real.exp (13*A)*H) :
    Bound ν₀ (2*p) (d.completeNoise hk X) (Real.exp (36*A)*H) := by
  let u := d.motion hk X
  let b := scan (d.walk X k) N θ k
  let c := scaling w A (r₀) X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have he : Bound ν₀ (2*p) (u.perturb.average (u.offset : Measure UnitTorus))
      (annularGain A p * Real.exp (10*A)) :=
    b.average_even W ((h₀).channels (endLevel)) (ρ:=(u.offset:Measure UnitTorus))
      (u.pairs.stencil (endLevel)) hp.ne' (Real.exp_pos _).le
      (fun i t => d.row_ceiling X k i.1.1 (place i t))
  refine (he.scale c).mono ?_
  rw [Real.norm_of_nonneg hc.le]
  refine (mul_le_mul hs (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le)
    (mul_nonneg (annularGain_nn _ _) (Real.exp_pos _).le) (hc.le.trans hs)).trans_eq ?_
  rw [←Real.exp_add,mul_right_comm,←Real.exp_add]
  ring_nf

theorem stepDirection_bound (hp : 0 < p) (hj : j < endIndex) (X : TangentV)
    (hg : annularGain A p ≤ Real.exp (13*A)) (ha : 1 ≤ A)
    (hs : scaling w A (r₀) X ≤ Real.exp (13*A)*H) :
    Bound ν₀ (2*p) (fun z => ∫ t, d.stepDirection hj X z t) (Real.exp (37*A)*H) := by
  have h := (d.completeNoise_bound (k:=j+1) hp hj X hg hs).sub
    (d.completeNoise_bound hp hj.le X hg hs) (by omega)
  have he := d.completeNoise_increment hj X
  refine (h.major (h.measured.congr he) (he.mono fun z hz => le_of_eq (congrArg norm hz.symm))).mono ?_
  rw [←add_mul,←two_mul,show 37*A=A+36*A by ring,Real.exp_add]
  have hc : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [ha,Real.add_one_le_exp A]) (Real.exp_pos _).le)
      (nonneg_of_mul_nonneg_right (hc.le.trans hs) (Real.exp_pos _))

end Board
end Gauge
end Critical.Shield.Method.Vary
