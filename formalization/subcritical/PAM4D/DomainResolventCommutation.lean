import PAM4D.OperatorLaplaceUniqueness
import PAM4D.OperatorLaplaceDuhamel

/-! Resolvents on one domain commute, and uniqueness of the tested
Laplace transform propagates that commutation to the observed flow. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def shiftedDomainOperator {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) (m : ℂ) : D →ₗ[ℂ] H :=
  A + m • D.subtype

theorem shiftedDomainResolvent_comp_comm {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) (m n : ℂ)
    (Rm Rn : H →ₗ[ℂ] D)
    (hRm : ∀ f, shiftedDomainOperator A m (Rm f) = f)
    (hRn : ∀ f, shiftedDomainOperator A n (Rn f) = f)
    (hLm : ∀ u, Rm (shiftedDomainOperator A m u) = u)
    (hLn : ∀ u, Rn (shiftedDomainOperator A n u) = u) (f : H) :
    Rm (Rn f : H) = Rn (Rm f : H) := by
  by_cases hmn : m = n
  · subst n
    have h (g : H) : Rm g = Rn g := by
      calc
        _ = Rm (shiftedDomainOperator A m (Rn g)) := congrArg Rm (hRn g).symm
        _ = _ := hLm (Rn g)
    calc
      _ = Rn (Rn f : H) := h _
      _ = _ := congrArg (fun u : D => Rn (u : H)) (h f).symm
  · have hShift (p q : ℂ) (u : D) : shiftedDomainOperator A p u =
        shiftedDomainOperator A q u + (p-q) • (u : H) := by
      simp only [shiftedDomainOperator, LinearMap.add_apply, LinearMap.smul_apply, Submodule.subtype_apply,
        sub_smul]
      abel
    have h1 := hLm (Rn f)
    rw [hShift m n, hRn, map_add, map_smul] at h1
    have h2 := hLn (Rm f)
    rw [hShift n m, hRm, map_add, map_smul] at h2
    have hFirst : (m-n) • Rm (Rn f : H) = Rn f - Rm f :=
      eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h1)
    have hSecond : (n-m) • Rn (Rm f : H) = Rm f - Rn f :=
      eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h2)
    have h : (m-n) • (Rm (Rn f : H) - Rn (Rm f : H)) = 0 := by
      rw [smul_sub, hFirst, show m - n = -(n-m) by ring, neg_smul, hSecond, neg_sub, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hmn))

variable [CompleteSpace H]

set_option maxHeartbeats 650000 in
/-- In the large-mass region the actual operator Laplace transforms
invert the same domain generator. A fixed inverse then commutes with
the original time-domain family. -/
theorem causalFlow_commutes_with_shiftedInverse {D : Submodule ℂ H} (A : D →ₗ[ℂ] H)
    (T : ℝ → H →L[ℂ] H) (a : ℝ)
    (hTI : ∀ m : ℂ, a ≤ m.re → IntegrableOn (fun s : ℝ => Complex.exp (-m*s) • T s) (Ioi 0))
    (hTc : ∀ {t : ℝ}, 0 < t → ContinuousAt T t)
    (hInv : ∀ m : ℂ, a ≤ m.re →
      ∃ R : H →ₗ[ℂ] D,
        (∀ f, (R f : H) = operatorLaplace m T f) ∧
        (∀ f, shiftedDomainOperator A m (R f) = f) ∧
        (∀ u, R (shiftedDomainOperator A m u) = u))
    {t : ℝ} (ht : 0 < t) :
    T t * operatorLaplace (a : ℂ) T = operatorLaplace (a : ℂ) T * T t := by
  let Rb := operatorLaplace (a : ℂ) T
  let F (s : ℝ) := T s * Rb
  let G (s : ℝ) := Rb * T s
  let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mul ℂ _ Rb
  let R : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := (ContinuousLinearMap.mul ℂ _).flip Rb
  have hLApply (S : H →L[ℂ] H) : L S = Rb * S := rfl
  have hRApply (S : H →L[ℂ] H) : R S = S * Rb := rfl
  have hRight (m : ℂ) (hm : a ≤ m.re) : IntegrableOn (fun s : ℝ => Complex.exp (-m*s) • F s) (Ioi 0) := by
    have h := R.integrable_comp (hTI m hm)
    simpa only [hRApply, smul_mul_assoc, F] using h
  have hLeft (m : ℂ) (hm : a ≤ m.re) : IntegrableOn (fun s : ℝ => Complex.exp (-m*s) • G s) (Ioi 0) := by
    have h := L.integrable_comp (hTI m hm)
    simpa only [hLApply, mul_smul_comm, G] using h
  have ha : a ≤ (a : ℂ).re := by simp
  change F t = G t
  refine causalBochnerLaplace_eq_at_of_eq_line F G a (hRight _ ha) (hLeft _ ha) ?_ ht
    ((hTc ht).mul continuousAt_const) (continuousAt_const.mul (hTc ht))
  intro τ
  let m := (a : ℂ) + τ * Complex.I
  have hm : a ≤ m.re := by simp [m, Complex.mul_re]
  change (∫ s : ℝ in Ioi 0, Complex.exp (-m*s) • F s) =
    (∫ s : ℝ in Ioi 0, Complex.exp (-m*s) • G s)
  have hR : (∫ s : ℝ in Ioi 0, Complex.exp (-m*s) • F s) = operatorLaplace m T * Rb := by
    have h := R.integral_comp_comm (hTI m hm)
    simpa only [hRApply, smul_mul_assoc, F, operatorLaplace] using h
  have hL : (∫ s : ℝ in Ioi 0, Complex.exp (-m*s) • G s) = Rb * operatorLaplace m T := by
    have h := L.integral_comp_comm (hTI m hm)
    simpa only [hLApply, mul_smul_comm, G, operatorLaplace] using h
  rw [hR, hL]
  obtain ⟨Ra,hRa,hRta,hLta⟩ := hInv (a : ℂ) ha
  obtain ⟨Rm,hRm,hRtm,hLtm⟩ := hInv m hm
  ext f : 1
  change operatorLaplace m T (operatorLaplace (a : ℂ) T f) =
    operatorLaplace (a : ℂ) T (operatorLaplace m T f)
  rw [← hRa f, ← hRm f, ← hRm, ← hRa]
  exact congrArg Subtype.val (shiftedDomainResolvent_comp_comm A m (a : ℂ) Rm Ra hRtm hRta hLtm hLta f)

end PAM4D
