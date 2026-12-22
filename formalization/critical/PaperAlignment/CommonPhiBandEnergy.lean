import PaperAlignment.CommonPhiLowArc

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBandEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {s : ℝ} {a : RealAxis.HeatSymbol}

variable {n σ : ℝ}

local notation "f₀" => Mass.unitVector

theorem normalized_bound (ht : 0 < t) (hu : t ≤ 1) (hd : 0 < δ)
    (R : UnitTorusOperator) (hR : ‖R‖ ≤ t/δ) : ‖fluctuation t R‖ ≤ 1+2/δ := by
  have hc := cutoffGreenSymbol_pos ht zero_lt_one
  have hb : (cutoffGreenSymbol t 1)⁻¹*t ≤ 2 := by
    have hh := correctionSymbol_le_inv_time ht zero_lt_one
    rw [spectral_inverse ht zero_lt_one] at hh
    have he := mul_le_mul_of_nonneg_right hh ht.le
    rw [inv_mul_cancel₀ ht.ne'] at he
    linarith only [he,hu]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),unit_norm,
    add_comm _ (1:ℝ)]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (R.le_of_opNorm_le hR f₀) (inv_nonneg.mpr hc.le)).trans ?_)
  rw [unit_norm,mul_one,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hb hd.le

theorem gate_energy {d : Kinetic} (hp : Principal d) {L : UnitTorusOperator}
    (hl : 0 ≤ price L u)
    (h : d.D u + V (u:UnitTorusL2) + L u = -(V f₀)) :
    3/4 * free_energy u ≤ ‖V‖*(‖(u:UnitTorusL2)‖+‖(u:UnitTorusL2)‖^2) := by
  have hh := congrArg (fun y : UnitTorusL2 => (⟪y,(u:UnitTorusL2)⟫_ℂ).re) h
  dsimp only at hh
  rw [inner_add_left,inner_add_left,inner_neg_left,Complex.add_re,Complex.add_re,
    Complex.neg_re] at hh
  have he (f : UnitTorusL2) : -(‖V‖*‖f‖*‖(u:UnitTorusL2)‖) ≤
      (⟪V f,(u:UnitTorusL2)⟫_ℂ).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _))))).1
  have hf := he f₀
  rw [unit_norm,mul_one] at hf
  unfold price at hl
  unfold free_energy
  linarith only [hh,hp u,hf,he u,hl]

variable {G H : KineticMatrix} {hH : matrixCube H (1/8)} {Z : Type}
  [MeasurableSpace Z] (p : Exposure Z hH s δ) (z : Z)
local notation "α₀" => matrixHeat H hH

def bandCharge (δ M : ℝ) := 4/3*M*((1+2/δ)+(1+2/δ)^2)

theorem energy_bound (hG : matrixCube G (1/8))
    (hD : p.bare.ref.D = (matrixKinetic G hG).D) (hp : Principal p.bare.ref)
    (ht : time s ≤ 1) (hσ : 0 < σ) (hV : ‖p.bare.V z‖ ≤ M/σ^2) :
    σ^2 * free_energy (centeredRay p z) ≤ bandCharge δ M := by
  have he := centeredRay_solution p z hG hD
  rw [screened_apply,Sample.apply] at he
  have hl : 0 ≤ price ((α₀).L s) (centeredRay p z) := by
    have hh := Screen.corr_pos (α₀) (time_pos s) (centeredRay p z)
    change 0 ≤ (⟪Screen.corr (α₀) ((Real.exp (-s))^2) _,_⟫_ℂ).re at hh
    rw [Screen.corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg] at hh
    exact hh
  have hu := gate_energy (u:=centeredRay p z) hp hl he
  have hn : ‖(centeredRay p z:UnitTorusL2)‖ ≤ 1+2/δ := by
    rw [centeredRay_coe]
    exact normalized_bound (time_pos _) ht p.pos _ (p.bound z)
  have hc := hu.trans (mul_le_mul_of_nonneg_left
    (add_le_add hn (pow_le_pow_left₀ (norm_nonneg _) hn 2)) (norm_nonneg _))
  have hd := p.pos
  have hx := hc.trans (mul_le_mul_of_nonneg_right hV (by positivity))
  rw [div_mul_eq_mul_div M,le_div_iff₀ (sq_pos_of_pos hσ)] at hx
  unfold bandCharge
  linarith only [hx]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
