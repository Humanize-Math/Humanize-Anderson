import Critical.AlarmWitness
import PaperAlignment.CommonPhiInitialWindow

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiQuietGapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}



open Micro
local notation "f₀" => Mass.unitVector

theorem quiet_ray {A : Hamiltonian} {t R : ℝ} {a : RealAxis.HeatSymbol}
    (ht : 0 < t) (hR : 0 < R) (y : UnitTorus) (hA : Screen.Lower a (Screen.form A) t (1/4)) :
    1/4 ≤ Screen.rayleigh a (Screen.form A) t (testing R y) := by
  obtain ⟨u,hu,hm⟩ := Alarm.supported_positive y hR
  refine le_csInf ⟨_,u,hu,hm,rfl⟩ ?_
  rintro _ ⟨v,hv,hv',rfl⟩
  rw [le_div_iff₀ hv',mul_comm t]
  have he := hA v
  rwa [div_mul_eq_mul_div,div_le_iff₀ ht] at he

theorem quiet_gap {t : ℝ} {Z : Type} [MeasurableSpace Z] (ht : 0 < t) (b : Sample Z)
    (u : Z) (hp : Principal b.ref) (hv : t*‖b.V u‖ ≤ 1/4) (hₐ : matrixCube Gₐ (1/8)) :
    Screen.Lower (α₀) (Screen.form (b.A u)) t (1/4) := by
  intro v
  have hh : ‖b.V u‖ ≤ (1/4)/t := (le_div_iff₀ ht).mpr ((mul_comm _ _).trans_le hv)
  have he : |(⟪b.V u v,(v:UnitTorusL2)⟫_ℂ).re| ≤ ‖b.V u‖*‖(v:UnitTorusL2)‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((b.V u).le_opNorm _) (norm_nonneg _)
  have hu : ∀ j, (α₀).ω j ≤ 3/2*massiveFrequency 1 j := hₐ.upper
  rw [Screen.level,Screen.mass,Screen.form,Sample.apply,inner_add_left,Complex.add_re]
  linarith only [Screen.initial_free ht hu v,hp v,(abs_le.mp he).1,
    mul_le_mul_of_nonneg_right hh (sq_nonneg ‖(v:UnitTorusL2)‖),
    show (1/2)/t*‖(v:UnitTorusL2)‖^2 = 2*((1/4)/t*‖(v:UnitTorusL2)‖^2) by ring]

end PhiPlane
end Critical.Shield.Prescribed
