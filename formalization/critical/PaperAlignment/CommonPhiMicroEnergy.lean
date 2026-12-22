import PaperAlignment.CommonPhiMicroForm
import Critical.AlarmMassState

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}



variable {G H : KineticMatrix} {hH : matrixCube H (1/8)} {s : ℝ} {Z : Type}
  [MeasurableSpace Z] (p : Exposure Z hH s δ) (z : Z)
local notation "α₀" => matrixHeat H hH
local notation "f₀" => Mass.unitVector

theorem unit_norm : ‖f₀‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _

theorem unit_price (U : UnitTorusOperator) : price U f₀ = (channel 0 0 U).re := by
  rw [price,←inner_conj_symm,Complex.conj_re]
  rfl

theorem screen_gap : Coercive ((α₀).screened s (p.bare.A z)) (time s) δ := by
  refine ⟨time_pos _,?_,p.gap z⟩
  intro u v
  rw [screened_apply,screened_apply,inner_add_left,inner_add_right,p.bare.symmetric z,sym_L]

def constantTest (t : ℝ) : UnitTorusDomain :=
  (cutoffGreenSymbol t 1:ℂ) • Stay.wave 0

theorem constant_coe (t : ℝ) :
    (constantTest t:UnitTorusL2) = (cutoffGreenSymbol t 1:ℂ) • f₀ := by
  rw [constantTest,Submodule.coe_smul_of_tower,Stay.wave_coe]

theorem constant_test (hG : matrixCube G (1/8)) (hp : p.bare.ref.D = (matrixKinetic G hG).D) :
    (α₀).screened s (p.bare.A z) (constantTest (time s)) =
      f₀ + p.bare.V z (constantTest (time s)) := by
  have he : matrixSymbol G 0 = 1 := by simp [matrixSymbol,matrixForm,periodicFrequency]
  have hh : matrixSymbol H 0 = 1 := by simp [matrixSymbol,matrixForm,periodicFrequency]
  have hd : p.bare.ref.D (Stay.wave 0) + (α₀).L s f₀ =
      ((1+correctionSymbol (time s) 1 : ℝ):ℂ) • f₀ := by
    have hc := Mass.diagonal_unit hH (Real.exp_pos (-s))
    rw [Alarm.diagonal,Screen.corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg,
      matrixKinetic_eq_heat,Stay.D_wave,hh,Stay.wave_coe] at hc
    rw [hp,matrixKinetic_eq_heat,Stay.D_wave,he]
    exact hc
  rw [screened_apply,Sample.apply,add_right_comm,constantTest,map_smul,
    Submodule.coe_smul_of_tower,Stay.wave_coe,
    show torusOperatorMode 1 0 = f₀ from rfl,map_smul,←smul_add,hd,smul_smul,
    ←Complex.ofReal_mul]
  have h₀ : cutoffGreenSymbol (time s) 1 * (1+correctionSymbol (time s) 1) = 1 := by
    rw [mul_add,mul_one,cutoffGreenSymbol_mul_correctionSymbol (time_pos _) zero_lt_one]
    rw [cutoffGreenSymbol]
    ring
  rw [h₀,Complex.ofReal_one,one_smul]

theorem insertion (b : Screen.Change t) (ht : 0 < t) (hu : ‖b.U‖ ≤ b.M/t) :
    Added b.U t b.M := by
  constructor
  · intro y
    rw [price,←inner_conj_symm,Complex.conj_re]
    exact b.mask.correction_nonneg (by linarith only [b.large]) ht _ _
  intro y
  have hd := (Complex.re_le_norm ⟪b.U y,y⟫_ℂ).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (b.U.le_of_opNorm_le hu y) (norm_nonneg _)))
  refine (mul_le_mul_of_nonneg_left hd ht.le).trans_eq ?_
  field_simp
  <;> ring

end Micro
end PhiPlane
end Critical.Shield.Prescribed
