import PaperAlignment.CommonPhiLowFilter
import PaperAlignment.CommonPhiLowSolve
import PaperAlignment.CommonPhiMicroFace

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLowArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def fluctuation (t : ℝ) (R : UnitTorusOperator) : UnitTorusL2 :=
  (((cutoffGreenSymbol t 1)⁻¹:ℝ):ℂ) • R f₀ - f₀

def smoothed (a : RealAxis.HeatSymbol) (t : ℝ) (R : UnitTorusOperator) :=
  ‖Mass.heat a t (fluctuation t R)‖^2

def driftRate (t : ℝ) (R : UnitTorusOperator) :=
  (readMode R - cutoffGreenSymbol t 1)/(cutoffGreenSymbol t 1)^2

variable {G H : KineticMatrix} {hH : matrixCube H (1/8)} {r : ℝ} {Z : Type}
  [MeasurableSpace Z] (p : Exposure Z hH s δ) (z : Z)
local notation "α₀" => matrixHeat H hH

def centeredRay := correctionVector (p.liftR z f₀) (constantTest (time s)) (cutoffGreenSymbol (time s) 1)

theorem centeredRay_coe :
    (centeredRay p z:UnitTorusL2) = fluctuation (time s) (p.resolved z) :=
  correction_coe (u:=p.liftR z f₀) (constant_coe _) (cutoffGreenSymbol_pos (time_pos _) zero_lt_one)

theorem centeredRay_solution (hG : matrixCube G (1/8))
    (hD : p.bare.ref.D = (matrixKinetic G hG).D) :
    (α₀).screened s (p.bare.A z) (centeredRay p z) = -(p.bare.V z f₀) :=
  correction_solution (u:=p.liftR z f₀) (constant_coe _) (cutoffGreenSymbol_pos (time_pos _) zero_lt_one)
    ((p.inverse z).apply_inverse _) (constant_test p z hG hD)

theorem centeredRay_drift (hG : matrixCube G (1/8))
    (hD : p.bare.ref.D = (matrixKinetic G hG).D) :
    (⟪-(p.bare.V z f₀),(centeredRay p z:UnitTorusL2)⟫_ℂ).re =
      driftRate (time s) (p.resolved z) + price (p.bare.V z) f₀ :=
  correction_scalar (u:=p.liftR z f₀) (screen_gap p z) (constant_coe _)
    (cutoffGreenSymbol_pos (time_pos _) zero_lt_one) ((p.inverse z).apply_inverse _)
      (constant_test p z hG hD) unit_norm

private theorem corrector_eq (a : RealAxis.HeatSymbol) (x : ℝ) :
    Screen.corr a (time x) = a.L x := by
  change Screen.corr a ((Real.exp (-x))^2) = _
  rw [Screen.corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg]

theorem low_arc (hG : matrixCube G (1/8)) (hp : p.bare.ref.D = (matrixKinetic G hG).D)
    (b : Exposure Z hH r δ) (hb : b.bare = p.bare) {g : ℝ}
    (hg : 0 < g) (ht : (1+g)*time r = time s) :
    smoothed (α₀) (time s) (p.resolved z) ≤
      (2/δ+2/g)*(time s*(driftRate (time s) (p.resolved z) -
        driftRate (time r) (b.resolved z))) := by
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
  have hu := spend_low (α₀) (time_pos _) hg ht p.pos _ _ hh
  rw [centeredRay_coe] at hu
  exact hu

end Micro
end PhiPlane
end Critical.Shield.Prescribed
