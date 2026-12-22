import Critical.CubePolynomial
import FixedMass.ScreeningWeightGeometry

/-! Weighted positive resolvents and off-diagonal decay in (T:gap).
The negative radial weight is large on the observed cell and small on
the forcing region. No smoothness of the cell indicators is required. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

abbrev weight (ψ : C(UnitTorus, ℝ)) := torusMultiplication (unitTorusExponentialWeight ψ)

def Smooth (ψ : C(UnitTorus, ℝ)) : Prop :=
  ContDiff ℝ ∞ (fun x => unitTorusExponentialWeight ψ (torusProjection4 1 x))

def Error (A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2) (ψ : C(UnitTorus, ℝ)) (d : ℝ) : Prop :=
  ∀ u v : UnitTorusDomain, (v:UnitTorusL2) = weight ψ (u:UnitTorusL2) →
    (⟪A v,(v:UnitTorusL2)⟫_ℂ).re - (⟪weight ψ (A u),(v:UnitTorusL2)⟫_ℂ).re ≤
      d * ‖(v:UnitTorusL2)‖^2

variable {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2} {R P X : UnitTorusOperator}
  {ψ : C(UnitTorus, ℝ)} {c d δ n w κ C : ℝ} {z : UnitTorus}

theorem Error.mono (h : Error A ψ c) (hle : c ≤ d) : Error A ψ d :=
  fun u v hv => (h u v hv).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

theorem weighted (hR : IsDomainInverse A R)
    (hgap : ∀ u : UnitTorusDomain, c * ‖(u:UnitTorusL2)‖^2 ≤
      (⟪A u,(u:UnitTorusL2)⟫_ℂ).re)
    (hd : d < c) (hs : Smooth ψ) (he : Error A ψ d) (f : UnitTorusL2) :
    ‖weight ψ (R f)‖ ≤ (c-d)⁻¹ * ‖weight ψ f‖ := by
  let u : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
  let v := unitDomainCutoff (unitTorusExponentialWeight ψ) hs u
  have hv : (v:UnitTorusL2) = weight ψ (u:UnitTorusL2) := rfl
  have herr := he u v hv
  rw [show A u = f from hR.apply_inverse f] at herr
  have hh := (Complex.re_le_norm ⟪weight ψ f,(v:UnitTorusL2)⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  change ‖(v:UnitTorusL2)‖ ≤ _
  rw [← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hd)]
  rcases (norm_nonneg (v:UnitTorusL2)).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact norm_nonneg _
  exact le_of_mul_le_mul_right (by nlinarith only [herr,hgap v,hh]) hz

def radial (z : UnitTorus) (w κ : ℝ) := -screeningDistanceWeight z w κ

theorem radial_smooth (z : UnitTorus) (hw : 0 < w) (κ : ℝ) : Smooth (radial z w κ) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (screeningDistanceWeight_smooth z hw κ).neg)

private theorem local_norm (hP : Cube.Restricts P z (C*w)) (hw : 0 < w)
    (h₁ : w ≤ 1) (hk : 0 ≤ κ) (u : UnitTorusL2) :
    ‖P u‖ ≤ Real.exp (κ*(1+2*Real.pi*C)) * ‖weight (radial z w κ) u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hP.acts u,torusMultiplication_coe
    (unitTorusExponentialWeight (radial z w κ)) u] with x hx he
  rw [weight,he,norm_mul]
  change ‖P u x‖ ≤ _ * (‖(Real.exp (-screeningDistanceWeight z w κ x):ℂ)‖ * ‖u x‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
  rcases le_or_gt (dist x z) (C*w) with hl|hl
  · refine hx.1.trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr ?_))
    rw [← sub_eq_add_neg,sub_nonneg]
    refine (screeningDistanceWeight_bounds z x hw h₁ hk).2.trans ?_
    have heq : κ/w * (w + 2*Real.pi*(C*w)) = κ*(1+2*Real.pi*C) := by
      field_simp
      ring
    refine le_trans ?_ heq.le
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*Real.pi)) w)
      (by positivity : 0 ≤ κ/w)
  · rw [hx.2 hl,norm_zero]
    positivity

structure Interior (X : UnitTorusOperator) (z : UnitTorus) (r : ℝ) : Prop where
  norm : ‖1-X‖ ≤ 1
  acts : ∀ u, ∀ᵐ x ∂(volume : Measure UnitTorus), dist x z < r → X u x = u x

private theorem outer_norm (hX : Interior X z (n^2*w)) (hw : 0 < w) (h₁ : w ≤ 1)
    (hk : 0 ≤ κ) (u : UnitTorusL2) :
    ‖weight (radial z w κ) ((1-X) u)‖ ≤ Real.exp (-(2*κ/3)*n^2)*‖u‖ := by
  let E := {x : UnitTorus | n^2*w ≤ dist x z}
  have hh (x : UnitTorus) (hx : x ∈ E) : radial z w κ x ≤ -(2*κ/3)*n^2 := by
    change -screeningDistanceWeight z w κ x ≤ _
    rw [neg_mul,neg_le_neg_iff]
    refine le_trans ?_ (screeningDistanceWeight_bounds z x hw h₁ hk).1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show n^2*w ≤ dist x z from hx) (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ κ/w))
    field_simp
    ring
  have he : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ E → ((1-X) u) x = 0 := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    filter_upwards [hX.acts u,Lp.coeFn_sub u (X u)] with x hx hx'
    intro h
    rw [hx',Pi.sub_apply,hx (lt_of_not_ge h),sub_self]
  refine (norm_exponentialWeight_source_le _ hh _ he).trans ?_
  exact mul_le_mul_of_nonneg_left (((1-X).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg _) hX.norm)) (Real.exp_pos _).le

theorem off_diagonal (hR : IsDomainInverse A R)
    (hgap : ∀ u : UnitTorusDomain, δ/w^2 * ‖(u:UnitTorusL2)‖^2 ≤
      (⟪A u,(u:UnitTorusL2)⟫_ℂ).re)
    (hw : 0 < w) (h₁ : w ≤ 1) (hd : 0 < δ) (hk : 0 ≤ κ)
    (he : Error A (radial z w κ) (δ/2/w^2))
    (hP : Cube.Restricts P z (C*w)) (hX : Interior X z (n^2*w)) :
    ‖P*R*(1-X)‖ ≤ (Real.exp (κ*(1+2*Real.pi*C))*(2/δ))*w^2*Real.exp (-(2*κ/3)*n^2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hi := div_lt_div_of_pos_right (half_lt_self hd) (sq_pos_of_pos hw)
  have hh := weighted hR hgap hi (radial_smooth z hw κ) he ((1-X) u)
  have hl := local_norm hP hw h₁ hk (R ((1-X) u))
  have hr := outer_norm hX hw h₁ hk u
  rw [show (δ/w^2-δ/2/w^2)⁻¹ = 2/δ*w^2 by
    rw [← sub_div,show δ-δ/2 = δ/2 by ring,inv_div]; ring] at hh
  refine hl.trans ((mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hr (by positivity))) (Real.exp_pos _).le).trans_eq ?_)
  ring

end Critical.Decay

