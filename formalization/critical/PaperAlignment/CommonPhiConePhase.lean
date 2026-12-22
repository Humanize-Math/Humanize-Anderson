import PaperAlignment.CommonPhiConeBase

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConePhaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}


theorem radial_factor (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (x : UnitTorus) :
    Real.exp (-screeningDistanceWeight 0 r κ x)*‖x‖ ≤
      (3/κ*r) * Mass.radial (κ/3) r x := by
  let d := κ/3*(dist x 0 / r)
  have he : 2*d ≤ screeningDistanceWeight 0 r κ x := by
    refine le_trans (le_of_eq ?_) (screeningDistanceWeight_bounds 0 x hr hu hκ.le).1
    unfold d
    ring
  have hd : ‖x‖ = 3/κ*r*d := by
    unfold d
    rw [dist_zero_right]
    field_simp
    ring
  have hh : ‖x‖ ≤ 3/κ*r*Real.exp d :=
    hd.le.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) (by positivity))
  refine (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg he)) hh
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,←Real.exp_add,show -(2*d)+d = -d by ring]
  rfl

theorem weighted_difference_ae (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (k : Grid 4) :
    ∀ᵐ x ∂unitμ, ‖localWeight κ r (mode k-mode 0) x‖ ≤
      (4 * Real.sqrt (massiveFrequency 1 k) * (3/κ*r)) * Mass.radial (κ/3) r x := by
  filter_upwards [torusMultiplication_coe
    (unitTorusExponentialWeight (Decay.radial 0 r κ)) (mode k-mode 0),
    Lp.coeFn_sub (mode k) (mode 0),torusOperatorMode_coe (L := 1) k,Mass.unit_ae]
      with x hx hs hk h₀
  change mode 0 x = 1 at h₀
  unfold localWeight Decay.weight
  rw [hx,hs,Pi.sub_apply,hk,h₀,norm_mul]
  change ‖(Real.exp (-screeningDistanceWeight 0 r κ x):ℂ)‖ * _ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have hf : FreeSum.Weight.freq k ≤ massiveFrequency 1 k :=
    le_add_of_nonneg_left zero_le_one
  refine (mul_le_mul_of_nonneg_left ((FreeSum.Weight.phase k x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hf) (by norm_num)) (norm_nonneg _))) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_assoc (4*Real.sqrt _)]
  exact mul_le_mul_of_nonneg_left (radial_factor hκ hr hu x) (by positivity)

end PhiPlane
end Critical.Shield.Prescribed
