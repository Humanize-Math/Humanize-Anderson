import FixedMass.PhysicalNonlinearChainIntegral

/-! The two integrated middle endpoints preserve the exponential
separation of the two remaining endpoints of a smoothed source. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem exists_unitTorus_integral_exp_distance_le_all_scales {β : ℝ} (hβ : 0 < β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → ∀ x : UnitTorus,
      (∫ y, Real.exp (-β*(dist x y/r))) ≤ B*r^4 := by
  obtain ⟨B,hB,hI⟩ := exists_unitHaar_lintegral_exp_distance_le hβ
  refine ⟨B,hB,?_⟩
  intro r hr x
  have hC : Continuous (fun y : UnitTorus ↦ Real.exp (-β*(dist x y/r))) := by fun_prop
  have hF : Integrable (fun y : UnitTorus => Real.exp (-β*(dist x y/r))) (volume : Measure UnitTorus) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := ofReal_integral_eq_lintegral_ofReal hF (.of_forall fun _ => Real.exp_nonneg _)
  have h := hI hr x
  rw [← he] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

theorem exists_unitTorus_integral_two_middle_exp_chain_le {β : ℝ} (hβ : 0 < β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → ∀ x y : UnitTorus,
      (∫ p : UnitTorus × UnitTorus,
        Real.exp (-β*(dist x p.1/r))*Real.exp (-β*(dist p.1 p.2/r))*Real.exp (-β*(dist p.2 y/r))
          ∂(volume : Measure UnitTorus).prod volume) ≤ B*r^8*Real.exp (-(β/2)*(dist x y/r)) := by
  obtain ⟨D,hD,hI⟩ := exists_unitTorus_integral_exp_distance_le_all_scales (half_pos hβ)
  refine ⟨D^2,sq_nonneg _,?_⟩
  intro r hr x y
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let G (p : UnitTorus × UnitTorus) := Real.exp (-β*(dist x p.1/r))*Real.exp (-β*(dist p.1 p.2/r))*
    Real.exp (-β*(dist p.2 y/r))
  let H (p : UnitTorus × UnitTorus) := Real.exp (-(β/2)*(dist x p.1/r))*Real.exp (-(β/2)*(dist p.1 p.2/r))
  let a := Real.exp (-(β/2)*(dist x y/r))
  have hG : Continuous G := by unfold G; fun_prop
  have hH : Continuous H := by unfold H; fun_prop
  have hGI : Integrable G ν := hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHI : Integrable H ν := hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPoint (p : UnitTorus × UnitTorus) : G p ≤ a*H p := by
    dsimp only [G,a,H]
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := (dist_triangle x p.1 y).trans (add_le_add_left (dist_triangle p.1 p.2 y) _)
    have hDist := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hr.le) (half_pos hβ).le
    have hLast : 0 ≤ β/2*(dist p.2 y/r) := by positivity
    rw [add_div,add_div,mul_add,mul_add] at hDist
    linarith only [hDist,hLast]
  have hInner (u : UnitTorus) : (∫ v : UnitTorus, H (u,v)) ≤ Real.exp (-(β/2)*(dist x u/r))*(D*r^4) := by
    rw [show (fun v => H (u,v)) = fun v => Real.exp (-(β/2)*(dist x u/r))*Real.exp (-(β/2)*(dist u v/r)) from rfl,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hI hr u) (Real.exp_nonneg _)
  have hOuter : Integrable (fun u : UnitTorus => Real.exp (-(β/2)*(dist x u/r))*(D*r^4)) :=
    (show Continuous (fun u : UnitTorus => Real.exp (-(β/2)*(dist x u/r))*(D*r^4)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ p,G p ∂ν) ≤ _
  calc
    _ ≤ ∫ p,a*H p ∂ν := integral_mono hGI (hHI.const_mul a) hPoint
    _ = a*(∫ u, ∫ v,H (u,v)) := by rw [integral_const_mul,integral_prod _ hHI]
    _ ≤ a*(∫ u : UnitTorus,Real.exp (-(β/2)*(dist x u/r))*(D*r^4)) :=
      mul_le_mul_of_nonneg_left (integral_mono hHI.integral_prod_left hOuter hInner) (Real.exp_nonneg _)
    _ ≤ a*((D*r^4)*(D*r^4)) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hI hr x) (by positivity)) (Real.exp_nonneg _)
    _ = _ := by dsimp only [a]; ring

end FixedMass
