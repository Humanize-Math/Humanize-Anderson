import Critical.AverageLocal
import Critical.CollarShift

/-! General dissipative shifts for the local resolvent average.
Compare to scalar damping τ = σ + ‖W‖, not to the minimum σ.
The energy estimates on the two sides cost only a single factor τ/σ. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1400000

def Dissipative (W : UnitTorusOperator) (σ : ℝ) : Prop :=
  ∀ u : UnitTorusL2, σ * ‖u‖^2 ≤ (⟪W u,u⟫_ℂ).im

theorem dissipative_of_parts {J Λ : UnitTorusOperator} {σ : ℝ}
    (hJ : J.adjoint = J) (hΛ : ∀ u, σ * ‖u‖^2 ≤ (⟪Λ u,u⟫_ℂ).re) :
    Dissipative (J - Complex.I • Λ) σ := by
  intro u
  have he : (⟪J u,u⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,hJ]
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_left,inner_smul_left]
  simpa [Complex.sub_im,Complex.mul_im,he] using hΛ u

def change (W : UnitTorusOperator) (τ : ℝ) := W + (Complex.I * (τ:ℂ)) • (1 : UnitTorusOperator)

theorem change_bound (W : UnitTorusOperator) {τ : ℝ} (h : ‖W‖ ≤ τ) :
    ‖change W τ‖ ≤ 2*τ := by
  have ht := (norm_nonneg W).trans h
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul (Complex.I * (τ:ℂ)) (1 : UnitTorusOperator),norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  have ho : ‖(1 : UnitTorusOperator)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]; exact le_rfl
  nlinarith only [h, mul_le_mul_of_nonneg_left ho ht]

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (a : ℝ) (W : UnitTorusOperator) (x : ℝ)

def damped : Hamiltonian :=
  pencil b ω P a 0 x + W.toLinearMap.comp UnitTorusDomain.subtype

def general := resolved (damped b ω P a W x)

theorem damped_eq (τ : ℝ) (u : UnitTorusDomain) :
    damped b ω P a W x u = pencil b ω P a τ x u + change W τ u := by
  simp only [damped,pencil,base,change,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.smul_apply,Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero]
  abel

variable {a W} {σ τ : ℝ}

theorem damped_im (hW : Dissipative W σ) (u : UnitTorusDomain) :
    σ * ‖(u:UnitTorusL2)‖^2 ≤ (⟪damped b ω P a W x u,(u:UnitTorusL2)⟫_ℂ).im := by
  change _ ≤ (⟪pencil b ω P a 0 x u + W u,(u:UnitTorusL2)⟫_ℂ).im
  rw [inner_add_left,Complex.add_im,pencil_form,Complex.ofReal_im,zero_mul,zero_mul,zero_mul,
    zero_add,zero_add]
  exact hW u

theorem general_spec (ha : 0 < a) (hs : 0 < σ) (hW : Dissipative W σ) :
    IsDomainInverse (damped b ω P a W x) (general b ω P a W x) ∧
      ‖general b ω P a W x‖ ≤ σ⁻¹ := by
  have h : Entrance (damped b ω P a W x) σ⁻¹ := {
    A := pencil b ω P a σ x
    R := inverse b ω P a σ x
    H := change W σ
    a := 0
    b := σ⁻¹
    reference := (spec b ω P ha hs (Complex.ofReal_im x).ge).1
    shift := damped_eq b ω P a W x σ
    start := fun u => by
      rw [zero_mul,zero_add,pencil_form,Complex.ofReal_im,zero_mul,zero_mul,add_zero,
        inv_mul_cancel_left₀ hs.ne']
    finish := fun u => by
      rw [zero_mul,zero_add,le_inv_mul_iff₀ hs]
      exact damped_im b ω P x hW u
    bound := by simp [abs_of_pos (inv_pos.mpr hs)] }
  exact h.resolved_spec

theorem two_energy_bounds {U V X Y q : ℝ} 
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hq : 0 ≤ q) (hs : 0 < σ) (hst : σ ≤ τ)
    (h₁ : σ*U^2 ≤ X*Y) (h₂ : τ*V^2 ≤ q*Y^2)
    (h₃ : Y^2 ≤ Y*(q*X) + 2*τ*U*V) :
    Y ≤ (16*(τ/σ)*q)*X := by
  have ht := hs.trans_le hst
  by_cases hb : Y ≤ 2*q*X
  · have hh := one_le_div hs |>.mpr hst
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 16*(τ/σ)) hq) hx)
  have he : 0 < Y := lt_of_le_of_lt (by positivity : 0 ≤ 2*q*X) (lt_of_not_ge hb)
  have hh : Y^2 ≤ 4*τ*U*V := by
    nlinarith only [h₃,mul_le_mul_of_nonneg_left (le_of_not_ge hb) hy]
  have hh' := pow_le_pow_left₀ (sq_nonneg Y) hh 2
  have h₄ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₅ : σ*Y^4 ≤ 16*τ*(X*Y*(q*Y^2)) := by
    calc
      _ = σ*(Y^2)^2 := by ring
      _ ≤ σ*(4*τ*U*V)^2 := mul_le_mul_of_nonneg_left hh' hs.le
      _ = 16*τ*(σ*U^2*(τ*V^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < σ*Y^3 by positivity)
  calc
    _ = σ*Y^4 := by ring
    _ ≤ _ := h₅
    _ = _ := by field_simp; ring

end Critical.LocalAverage
