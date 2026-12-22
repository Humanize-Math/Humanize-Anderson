import PaperAlignment.CommonPhiMoveRate
import Critical.AlarmMassSlices
import Critical.SeedVolume
import Critical.AnnulusFreePhase
import Critical.AlarmColumnDecay

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}


abbrev localWeight (κ r : ℝ) := Decay.weight (Decay.radial 0 r κ)

theorem weighted_mode_ae (κ r : ℝ) (k : Grid 4) :
    ∀ᵐ x ∂unitμ, ‖localWeight κ r (mode k) x‖ =
      Real.exp (-screeningDistanceWeight 0 r κ x) := by
  filter_upwards [torusMultiplication_coe
    (unitTorusExponentialWeight (Decay.radial 0 r κ)) (mode k),
    torusOperatorMode_coe (L := 1) k] with x hx hk
  unfold localWeight Decay.weight
  rw [hx,hk,norm_mul]
  change ‖(Real.exp (-screeningDistanceWeight 0 r κ x):ℂ)‖ * _ = _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]

def coneFloor (κ : ℝ) := Real.exp (-(κ * (1+2*Real.pi)))

theorem weighted_mode_lower (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (k : Grid 4) :
    coneFloor κ * r^2 ≤ ‖localWeight κ r (mode k)‖ := by
  let S := Metric.ball (0:UnitTorus) (r/2)
  let u := localWeight κ r (mode k)
  have he : (coneFloor κ * r^2)^2 = ∫ _ in S, (coneFloor κ)^2 ∂unitμ := by
    rw [setIntegral_const,smul_eq_mul,show (unitμ).real S = r^4 by
      unfold S
      rw [ball_small 0 (half_pos hr) (by linarith only [hu]),mul_div_cancel₀ _ (by norm_num)]]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he,← complexL2_integral_norm_sq]
  have hi := (Lp.memLp u).norm.integrable_sq
  refine (integral_mono_ae (integrable_const _) hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _))
  filter_upwards [ae_restrict_of_ae (weighted_mode_ae κ r k),
    ae_restrict_mem (show MeasurableSet S from measurableSet_ball)] with x hx hs
  change (coneFloor κ)^2 ≤ ‖localWeight κ r (mode k) x‖^2
  rw [hx]
  refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg ?_)) 2
  have hd : dist x 0 ≤ r := (Metric.mem_ball.mp hs).le.trans (half_le_self hr.le)
  refine (screeningDistanceWeight_bounds 0 x hr hu hκ.le).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*Real.pi))) (by positivity)).trans_eq ?_
  field_simp
  <;> ring

end PhiPlane
end Critical.Shield.Prescribed
