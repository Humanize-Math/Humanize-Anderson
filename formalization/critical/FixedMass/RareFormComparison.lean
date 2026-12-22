import FixedMass.SharpSobolev

/-! Quadratic order of the weak solutions of the rare-profile equations,
v9, Proposition 7.1. All three forms act on the same form domain. -/

namespace FixedMass

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem weak_solution_quadratic_max (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSym : ∀ x y, A x y = A y x) (hPos : ∀ x, 0 ≤ A x x)
    (f : V →ₗ[ℝ] ℝ) (u : V) (hu : ∀ z, A u z = f z) (v : V) :
    2 * f v - A v v ≤ f u := by
  have h := hPos (u - v)
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [hSym v u, hu u, hu v] at h
  linarith

theorem weak_solution_form_order_of_energy (B K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hBSym : ∀ x y, B x y = B y x)
    (hKSym : ∀ x y, K x y = K y x) (hKPos : ∀ x, 0 ≤ K x x)
    (hBK : ∀ x, κ * K x x ≤ B x x)
    (f : V →ₗ[ℝ] ℝ) (u v w : V) (hu : B u u ≤ f u)
    (hv : ∀ z, B v z = f z) (hw : ∀ z, K w z = f z) :
    0 ≤ f u ∧ f u ≤ f v ∧ f v ≤ κ⁻¹ * f w := by
  have hBPos (z : V) : 0 ≤ B z z := (mul_nonneg hκ.le (hKPos z)).trans (hBK z)
  refine ⟨(hBPos u).trans hu, ?_, ?_⟩
  · have h := weak_solution_quadratic_max B hBSym hBPos f v hv u
    linarith only [h,hu]
  · let Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := κ • K
    have hQ (x y : V) : Q x y = κ * K x y := rfl
    have hQSym (x y : V) : Q x y = Q y x := by rw [hQ, hQ, hKSym x y]
    have hQPos (x : V) : 0 ≤ Q x x := by rw [hQ]; exact mul_nonneg hκ.le (hKPos x)
    have hSolve (z : V) : Q (κ⁻¹ • w) z = f z := by
      rw [hQ, map_smul, LinearMap.smul_apply, smul_eq_mul, hw, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    have h := weak_solution_quadratic_max Q hQSym hQPos f _ hSolve v
    rw [hQ, map_smul, smul_eq_mul] at h
    linarith only [h, hBK v, hv v]

theorem weak_solution_form_order (A B K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hBSym : ∀ x y, B x y = B y x)
    (hKSym : ∀ x y, K x y = K y x) (hKPos : ∀ x, 0 ≤ K x x)
    (hAB : ∀ x, B x x ≤ A x x) (hBK : ∀ x, κ * K x x ≤ B x x)
    (f : V →ₗ[ℝ] ℝ) (u v w : V) (hu : ∀ z, A u z = f z)
    (hv : ∀ z, B v z = f z) (hw : ∀ z, K w z = f z) :
    0 ≤ f u ∧ f u ≤ f v ∧ f v ≤ κ⁻¹ * f w :=
  weak_solution_form_order_of_energy B K hκ hBSym hKSym hKPos hBK f u v w
    ((hAB u).trans_eq (hu u)) hv hw

theorem weak_solution_unique_of_positive_form (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hPos : ∀ x ≠ 0, 0 < A x x) (f : V →ₗ[ℝ] ℝ)
    {u v : V} (hu : ∀ z, A u z = f z) (hv : ∀ z, A v z = f z) : u = v := by
  by_contra h
  have h₀ := hPos (u - v) (sub_ne_zero.mpr h)
  simp only [map_sub, LinearMap.sub_apply, hu, hv, sub_self, lt_irrefl] at h₀

open MeasureTheory PAM4D in
theorem rare_profile_weak_solution_order (hTalenti : TalentiSharpSobolev4)
    {strength t ν : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (ht : t ≤ 1) (hν : ν ≤ 1) (hν₀ : 0 < ν)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    (hCost : (∫ x, (h x) ^ 2) ≤ 2 * ldBudget strength ν t * varianceFlow strength t)
    (s : V → Coordinates 4 → ℝ) (ds : V → Fin 4 → Coordinates 4 → ℝ)
    (hs : ∀ z, MemLp (s z) 2 volume) (hds : ∀ z i, MemLp (ds z i) 2 volume)
    (hWeak : ∀ z, hasWeakGradient4 (s z) (ds z))
    (freeCorrection screening : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hCorrection : ∀ z, 0 ≤ freeCorrection z z) (hScreen : ∀ z, 0 ≤ screening z z)
    (A B K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hBSym : ∀ x y, B x y = B y x)
    (hKSym : ∀ x y, K x y = K y x)
    (hK : ∀ z, K z z = gradientEnergy4 (ds z) + freeCorrection z z)
    (hB : ∀ z, B z z = K z z - ∫ x, h x * (s z x) ^ 2)
    (hA : ∀ z, A z z = B z z + screening z z)
    (f : V →ₗ[ℝ] ℝ) (u v w : V) (hu : ∀ z, A u z = f z)
    (hv : ∀ z, B v z = f z) (hw : ∀ z, K w z = f z) :
    let κ := 1 - Real.sqrt (1 - ν)
    0 ≤ f u ∧ f u ≤ f v ∧ f v ≤ κ⁻¹ * f w := by
  intro κ
  have hκ : 0 < κ := by
    refine sub_pos.mpr ?_
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (sub_nonneg.mpr hν)
      (show 1 - ν < 1 by linarith)
  have hKPos (z : V) : 0 ≤ K z z := by
    rw [hK]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hCorrection z)
  have hAB (z : V) : B z z ≤ A z z := by rw [hA]; exact le_add_of_nonneg_right (hScreen z)
  have hBK (z : V) : κ * K z z ≤ B z z := by
    rw [hB, hK]
    exact (rareProfile_gradient_coercivity hTalenti hstrength hcrit ht hν hh (hs z) (hds z)
      (hWeak z) hCost (hCorrection z)).2
  exact weak_solution_form_order A B K hκ hBSym hKSym hKPos hAB hBK f u v w hu hv hw

end FixedMass
