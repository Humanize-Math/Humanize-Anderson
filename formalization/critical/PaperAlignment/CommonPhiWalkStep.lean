import PaperAlignment.CommonPhiLowArc
import PaperAlignment.CommonPhiMicroEvaluate

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiWalkStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "f₀" => Mass.unitVector
variable {G H : KineticMatrix} {hH : matrixCube H (1/8)} {r : ℝ} {Z : Type}
  [MeasurableSpace Z] (p : Exposure Z hH s δ) (z : Z)
local notation "α₀" => matrixHeat H hH

open private corrector_eq from PaperAlignment.CommonPhiLowArc

theorem walk_arc (hG : matrixCube G (1/8)) (hp : p.bare.ref.D = (matrixKinetic G hG).D)
    (b : Exposure Z hH r δ) (hb : b.bare = p.bare) {g : ℝ}
    (hg : 0 < g) (ht : (1+g)*time r = time s) :
    δ*‖fluctuation (time s) (p.resolved z) - fluctuation (time r) (b.resolved z)‖^2 ≤
      time s*driftRate (time s) (p.resolved z) - (1+g)*time r*driftRate (time r) (b.resolved z) := by
  have hb' : b.bare.ref.D = (matrixKinetic G hG).D := by rw [hb,hp]
  have hy : (α₀).screened s (p.bare.A z) (centeredRay b z) +
      (Screen.corr (α₀) (time r)-Screen.corr (α₀) (time s)) (centeredRay b z) =
      -(p.bare.V z f₀) := by
    have hh := centeredRay_solution b z hG hb'
    rw [hb,screened_apply] at hh
    rw [screened_apply,ContinuousLinearMap.sub_apply,corrector_eq,corrector_eq]
    exact Eq.trans (by abel) hh
  have hh := (screen_gap p z).jump (centeredRay_solution p z hG hp) hy
  have hd := centeredRay_drift b z hG hb'
  rw [hb] at hd
  rw [centeredRay_drift p z hG hp,hd,add_sub_add_right_eq_sub] at hh
  have he := low_price (α₀) (time_pos _) hg ht (centeredRay b z)
  have hc := (le_add_of_nonneg_right ((mul_nonneg hg.le (sq_nonneg _)).trans he)).trans hh
  rw [centeredRay_coe,centeredRay_coe,norm_sub_rev,mul_sub] at hc
  rw [ht]
  exact hc

theorem walk_jump (b : Exposure Z hH s δ) (hp : Added P (time s) M)
    (hV : b.bare.V z = p.bare.V z + P) (hD : b.bare.ref.D = p.bare.ref.D) :
    δ*‖fluctuation (time s) (b.resolved z) - fluctuation (time s) (p.resolved z)‖^2 ≤
      time s*driftRate (time s) (p.resolved z) - time s*driftRate (time s) (b.resolved z) := by
  let u := p.liftR z f₀
  let v := b.liftR z f₀
  have hu : (α₀).screened s (p.bare.A z) u = f₀ := (p.inverse z).apply_inverse _
  have hv : (α₀).screened s (p.bare.A z) v + P (v:UnitTorusL2) = f₀ := by
    have hh : (α₀).screened s (b.bare.A z) v = f₀ := (b.inverse z).apply_inverse _
    rw [screened_apply,Sample.apply,hV,hD,ContinuousLinearMap.add_apply] at hh
    rw [screened_apply,Sample.apply]
    refine Eq.trans ?_ hh
    abel
  have hh := (screen_gap p z).jump (u:=u) (v:=v) (P:=P) hu hv
  have he := (le_add_of_nonneg_right (mul_nonneg (time_pos _).le (hp.positive v))).trans hh
  let c := cutoffGreenSymbol (time s) 1
  have hc : 0 < c := cutoffGreenSymbol_pos (time_pos _) zero_lt_one
  change δ*‖b.resolved z f₀-p.resolved z f₀‖^2 ≤
    time s * (readMode (p.resolved z)-readMode (b.resolved z)) at he
  rw [fluctuation,fluctuation,sub_sub_sub_cancel_right,←smul_sub,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),mul_pow,inv_pow,
    driftRate,driftRate,←mul_sub,←sub_div,sub_sub_sub_cancel_right,←mul_div_assoc]
  refine le_trans ?_ (div_le_div_of_nonneg_right he (sq_nonneg c))
  unfold c
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem walk_begin (hG : matrixCube G (1/8))
    (hD : p.bare.ref.D = (matrixKinetic G hG).D) :
    δ*‖fluctuation (time s) (p.resolved z)‖^2 ≤
      time s*driftRate (time s) (p.resolved z) + time s*readMode (p.bare.V z) := by
  have hh := (screen_gap p z).lower (centeredRay p z)
  rw [centeredRay_coe,diag,centeredRay_solution p z hG hD,centeredRay_drift p z hG hD,
    unit_price,mul_add] at hh
  exact hh

end Micro
end PhiPlane
end Critical.Shield.Prescribed
