import PaperAlignment.PowerLensColumn
import Critical.JointOffGaussianLink
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensPositiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Seed Modes
local notation "E₀" => torusOperatorFourierBasis 1

private theorem mode_nonzero (a : HeatSymbol) (k : Grid 4) :
    (E₀).repr (outgoing (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : 2*(1/2:ℝ) ≤ 1^2) (by norm_num) a 0) k ≠ 0 := by
  have hp : 0 < price 1 (1/2) (a.ω k) :=
    mul_pos (ratio_nonneg (by norm_num) (by norm_num) zero_lt_one)
      (ratio_nonneg (by norm_num) (by norm_num) (a.pos k))
  have he {t : ℝ} (ht : 0 < t) :
      (E₀).repr (physicalHeatVector ht 0) k = (Real.exp (-t*frequency k) : ℂ) := by
    rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,← inner_conj_symm,
      Shield.Alarm.OffBall.Gaussian.heat_coeff,map_mul,Complex.conj_ofReal]
    simp [torusOperatorModeFn]
  rw [outgoing,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,rescale,
    torusFourierMultiplier_repr,he]
  simp only [one_pow,Complex.ofReal_one,one_mul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

private theorem beam_nonconstant (a : HeatSymbol) :
    let f := profile (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2)
      (by norm_num) (by norm_num) a 0
    ∃ z, f z ≠ f 0 := by
  intro f
  let k : Grid 4 := fun _ => 1
  have hk : k ≠ 0 := by
    intro h
    have hu := congrFun h 0
    norm_num [k] at hu
  by_contra! h
  have he : outgoing (by norm_num : (0:ℝ)<1/2)
      (by norm_num : 2*(1/2:ℝ) ≤ 1^2) (by norm_num) a 0 =
      (f 0) • torusOperatorMode 1 (0:Grid 4) := by
    apply Lp.ext
    filter_upwards [profile_ae (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2)
      (by norm_num) (by norm_num) a 0,Lp.coeFn_smul (f 0) (torusOperatorMode 1 (0:Grid 4)),
      torusOperatorMode_zero_coe (L:=1)] with z hz ht ht'
    refine hz.symm.trans ?_
    rw [ht,Pi.smul_apply,ht']
    change f z = f 0 • ((((1:ℝ)⁻¹)^2:ℝ):ℂ)
    rw [h z,inv_one,one_pow,Complex.ofReal_one,smul_eq_mul,mul_one]
  apply mode_nonzero a k
  rw [he,map_smul,lp.coeFn_smul,Pi.smul_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,(torusOperatorMode_orthonormal 1).2 hk,smul_zero]

theorem nominal_positive (a : HeatSymbol) :
    0 < column_bound.choose ∧ 0 < profile_bound.choose ∧ 0 < diff_columns.choose := by
  let hr : (0:ℝ) < 1 := by norm_num
  let ht : (0:ℝ) < 1/2 := by norm_num
  let h : 2*(1/2:ℝ) ≤ 1^2 := by norm_num
  let hu : (1:ℝ)^2 ≤ 1 := by norm_num
  let f := profile hr ht h hu a 0
  obtain ⟨z,hz⟩ := beam_nonconstant a
  change f z ≠ f 0 at hz
  let x := -unitScreeningGridCentre 1 (0:Cell 1)
  have he : tile x (0:Cell 1) = 0 := neg_add_cancel _
  have hx (y : UnitTorus) : tile (x+y) (0:Cell 1) = y := by unfold tile x;abel
  refine ⟨?_,?_,?_⟩
  · by_contra! hc
    have ha := column_bound.choose_spec.2 hr ht h hu a 0
    have h₀ := norm_le_zero_iff.mp (ha.trans (by linarith only [hc]))
    exact hz (by unfold f profile;rw [h₀];simp)
  · by_contra! hd
    have hy (u : UnitTorus) : f u = 0 := by
      have hh := (profile_bound.choose_spec.2 (n:=1) hr ht h hu a
        (by norm_num : 1/((1:ℕ):ℝ) ≤ (1:ℝ)) (x+u) 0).size.bound 0
      rw [hx] at hh
      exact norm_le_zero_iff.mp (hh.trans hd)
    exact hz ((hy z).trans (hy 0).symm)
  by_contra! hd
  have hh := (diff_columns.choose_spec.2 (n:=1) hr ht h hu a
    (by norm_num : 1/((1:ℕ):ℝ) ≤ (1:ℝ)) x 0 z).bound 0
  rw [Pi.sub_apply,hx,he] at hh
  exact hz (sub_eq_zero.mp (norm_le_zero_iff.mp
    (hh.trans (mul_nonpos_of_nonpos_of_nonneg hd (by positivity)))))

end Critical.Tangent.FreeSum.Weight
end
