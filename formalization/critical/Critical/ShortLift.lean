import Critical.ShortExpansion

/-!
# Lifting the physical equation into the short-test expansion

All equations with an unbounded operator are evaluated on the common
Fourier domain. The first inverse determines a lifted vector there.
The second inverse is used only after computing the full error of its
equation, so there is no assumption on a difference of two generators.
-/
noncomputable section
namespace Critical.ShortTest.ShortLift
open FixedMass PAM4D
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {T₀ T₁ D : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
  {K₀ L P S G U : UnitTorusOperator} {w : ℝ} {ψ f : UnitTorusL2}

def h (G U : UnitTorusOperator) (ψ : UnitTorusL2) : UnitTorusL2 := ψ - G (U ψ)

def hDomain (hG : IsDomainInverse T₀ G) (U : UnitTorusOperator)
    (hψ : ψ ∈ UnitTorusDomain) : UnitTorusDomain :=
  ⟨ψ,hψ⟩ - ⟨G (U ψ),hG.inDomain _⟩

@[simp] theorem hDomain_coe (hG : IsDomainInverse T₀ G) (U : UnitTorusOperator)
    (hψ : ψ ∈ UnitTorusDomain) :
    (hDomain hG U hψ : UnitTorusL2) = h G U ψ := rfl

def V (w : ℝ) (U G : UnitTorusOperator) : UnitTorusOperator :=
  ((w^2:ℝ):ℂ) • (-U + U * G * U)

def R (w : ℝ) (S : UnitTorusOperator) : UnitTorusOperator :=
  (((w^2)⁻¹:ℝ):ℂ) • S

def e (w : ℝ) (T₁ D : UnitTorusDomain →ₗ[ℂ] UnitTorusL2)
    (U : UnitTorusOperator) (v : UnitTorusDomain) : UnitTorusL2 :=
  ((w^2:ℝ):ℂ) • (T₁ v - (D v + U (v:UnitTorusL2)))

theorem R_eq (w : ℝ) (S : UnitTorusOperator) :
    R w S = (w⁻¹ ^ 2 : ℝ) • S := by
  rw [R,Complex.coe_smul,inv_pow]

theorem R_adjoint (w : ℝ) (hS : S.adjoint = S) : (R w S).adjoint = R w S := by
  rw [R,map_smulₛₗ,Complex.conj_ofReal,hS]

theorem R_smul (hw : 0 < w) (S : UnitTorusOperator) (u : UnitTorusL2) :
    R w S (((w^2:ℝ):ℂ) • u) = S u := by
  rw [R,ContinuousLinearMap.smul_apply,map_smul,smul_smul,← Complex.ofReal_mul,
    inv_mul_cancel₀ (sq_pos_of_pos hw).ne',Complex.ofReal_one,one_smul]

/-- The correction vector and its heat image are obtained before the
change of units. Only the left inverse on the free domain is used. -/
theorem correction (hG : IsDomainInverse T₀ G)
    (ht : ∀ v, T₀ v = D v + L (v:UnitTorusL2) + U (v:UnitTorusL2))
    (hk : ∀ v, K₀ (D v + L (v:UnitTorusL2)) = (v:UnitTorusL2))
    (hl : ∀ u, L (K₀ u) = P u) (hψ : ψ ∈ UnitTorusDomain) :
    K₀ ((-U + U * G * U) ψ) = -G (U ψ) ∧
    D (hDomain hG U hψ) + U (h G U ψ) =
      D ⟨ψ,hψ⟩ - P ((-U + U * G * U) ψ) := by
  let v : UnitTorusDomain := ⟨G (U ψ),hG.inDomain _⟩
  have he : D v + L (v:UnitTorusL2) + U (v:UnitTorusL2) = U ψ :=
    (ht v).symm.trans (hG.apply_inverse _)
  have hv : (-U + U * G * U) ψ = -(D v + L (v:UnitTorusL2)) := by
    change -U ψ + U (v:UnitTorusL2) = _
    rw [← he]
    abel
  have hh : K₀ ((-U + U * G * U) ψ) = -(v:UnitTorusL2) := by
    rw [hv,map_neg,hk]
  refine ⟨hh,?_⟩
  change D (⟨ψ,hψ⟩ - v) + U (ψ - (v:UnitTorusL2)) = _
  rw [map_sub,map_sub,← hl,hh,map_neg,← he]
  abel

/-- The scaled expansion of the actual test. The heat identity for f
is stated at the same scale as the test and can be used directly. -/
theorem expansion (K' : UnitTorusOperator) (hw : 0 < w)
    (hK : (R w K₀).adjoint = R w K₀) (hP : P.adjoint = P) (hS : S.adjoint = S)
    (hG : IsDomainInverse T₀ G) (hi : IsDomainInverse T₁ S)
    (ht : ∀ v, T₀ v = D v + L (v:UnitTorusL2) + U (v:UnitTorusL2))
    (hk : ∀ v, K₀ (D v + L (v:UnitTorusL2)) = (v:UnitTorusL2))
    (hl : ∀ u, L (K₀ u) = P u) (hψ : ψ ∈ UnitTorusDomain)
    (hf : f = ((w^2:ℝ):ℂ) • D ⟨ψ,hψ⟩) (hfree : R w K₀ f = ψ - P ψ) :
    Expansion (R w K₀) P (R w S) (V w U G) K' f ψ (h G U ψ)
      (e w T₁ D U (hDomain hG U hψ)) := by
  obtain ⟨hk',hv⟩ := correction hG ht hk hl hψ
  refine ⟨hK,hP,R_adjoint w hS,hfree,?_,?_⟩
  · rw [V,ContinuousLinearMap.smul_apply,R_smul hw,hk',h,sub_eq_add_neg]
  · rw [hf,R_smul hw,V,ContinuousLinearMap.smul_apply,map_smul,e,
      ← smul_sub,R_smul hw]
    apply short_defect hi (h := hDomain hG U hψ)
    rw [hDomain_coe,hv]
    abel

end Critical.ShortTest.ShortLift
