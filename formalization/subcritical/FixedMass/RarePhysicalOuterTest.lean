import FixedMass.RareMarkedContinuousCutoff
import FixedMass.RareRayleighDilationBall
import FixedMass.PhysicalNonlinearTestWeight

/-! The two outer factors of a weighted product test each carry one
inverse spatial radius in the physical unit torus. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rarePhysicalOuterTestUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rarePhysicalDilation (L : ℝ) [Fact (0 < L)] : PAMTorus L ≃ₜ UnitTorus :=
  Homeomorph.piCongrRight (fun _ : Fin 4 ↦
    AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero)

theorem rarePhysicalDilation_apply (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    rarePhysicalDilation L x = rareTorusDilation L x := rfl

def rarePhysicalOuterTest (L : ℝ) [Fact (0 < L)] {f : Coordinates 4 → ℝ}
    (hf : Continuous f) (hFc : HasCompactSupport f) (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    C(UnitTorus, ℝ) :=
  let F := rareCenteredContinuousPeriodization L hf hFc hSupp
  let D := rarePhysicalDilation L
  ⟨fun x ↦ L*F (D.symm x),continuous_const.mul (F.continuous.comp D.symm.continuous)⟩

theorem rarePhysicalOuterTest_weighted_bound (L : ℝ) [Fact (0 < L)] {f : Coordinates 4 → ℝ}
    (hf : Continuous f) (hFc : HasCompactSupport f) (hSupp : tsupport f ⊆ rareCenteredOpenCell L)
    {A : ℝ} (hA : ∀ x, (1+‖x‖)^12*‖f x‖ ≤ A) (x : UnitTorus) :
    |rarePhysicalOuterTest L hf hFc hSupp x| ≤ (A/L⁻¹)*coarsePolynomialWeight L⁻¹ x := by
  have hL : 0 < L := Fact.out
  let z := rareCenteredRepresentative L ((rarePhysicalDilation L).symm x)
  have hDist : ‖x‖/L⁻¹ = ‖z‖ := by
    rw [← dist_zero_right x]
    have h := rareTorusDilation_dist_zero L ((rarePhysicalDilation L).symm x)
    rw [← rarePhysicalDilation_apply,Homeomorph.apply_symm_apply] at h
    rw [h,mul_comm, mul_div_cancel_right₀ _ (inv_pos.mpr hL).ne']
  have hPow : (1+‖z‖^2)^6 ≤ (1+‖z‖)^12 := by
    have hp : (1+‖z‖^2) ≤ (1+‖z‖)^2 := by nlinarith only [norm_nonneg z]
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖^2) hp 6
  have h := (mul_le_mul_of_nonneg_right hPow (norm_nonneg (f z))).trans (hA z)
  have hz : 0 < (1+‖z‖^2)^6 := by positivity
  change |L*f z| ≤ (A/L⁻¹)*coarsePolynomialWeight L⁻¹ x
  rw [coarsePolynomialWeight,hDist,abs_mul,abs_of_pos hL,div_inv_eq_mul,mul_comm A L, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ hz).mpr (by simpa only [Real.norm_eq_abs,mul_comm] using h)

end FixedMass
