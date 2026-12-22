import Critical.ShortRandom
import Critical.FreeReference

/-!
# Rescaling the two short resolvents, §13

The inverse at w is for B + U. At Mw the free term changes by -D₀
and the bounded perturbation changes by U₀. All hypotheses about
inversion refer to the unscaled operators on the common Fourier domain.
-/

noncomputable section
namespace Critical.ShortTest.Random
open FixedMass PAM4D Readout
open scoped InnerProductSpace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] (d : Random Ω)

def up (B : UnitTorusOperator) : UnitTorusOperator :=
  ((d.w^2 : ℝ) : ℂ) • B

def down (G : UnitTorusOperator) : UnitTorusOperator :=
  (((d.w^2)⁻¹ : ℝ) : ℂ) • G

def W (ω : Ω) : UnitTorusOperator := d.down (d.G ω)

private theorem nonzero (hw : 0 < d.w) : ((d.w^2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pow_pos hw 2).ne'

private theorem down_inverse {T : Hamiltonian} {A : UnitTorusOperator}
    (hw : 0 < d.w) (hi : IsDomainInverse T A) :
    IsDomainInverse (((d.w^2 : ℝ) : ℂ) • T) (d.down A) := by
  rw [down,Complex.ofReal_inv]
  exact Readout.scaled_inverse hi (d.nonzero hw)

private theorem double_step {B : Hamiltonian} {K G U : UnitTorusOperator}
    (hk : IsDomainInverse B K)
    (hg : IsDomainInverse (B + U.toLinearMap.comp UnitTorusDomain.subtype) G) :
    G - K = K * (-U + U*G*U) * K := by
  have h₁ := inverse_step (H := U) hk hg (fun _ => rfl)
  have h₂ := inverse_step (H := -U) hg hk (by
    intro u
    change B u = B u + U (u:UnitTorusL2) + (-U) (u:UnitTorusL2)
    rw [ContinuousLinearMap.neg_apply,add_neg_cancel_right])
  rw [mul_neg,neg_mul] at h₂
  have hu : G = K - G*U*K := by
    simpa only [sub_eq_add_neg] using sub_eq_iff_eq_add'.mp h₂
  calc
    G - K = -(K - G) := by abel
    _ = -(K*U*G) := by rw [h₁]
    _ = -(K*U*(K - G*U*K)) := by rw [← hu]
    _ = _ := by
      simp only [mul_add,mul_neg,add_mul,mul_sub,neg_mul,mul_assoc]
      abel

/-- Two uses of the resolvent identity give the exact effective potential.
The two inverse scalings cancel one factor of w². -/
theorem effective_identity (ω : Ω) {B : Hamiltonian} {K₀ : UnitTorusOperator}
    (hw : 0 < d.w) (hK : d.K = d.down K₀)
    (hk : IsDomainInverse B K₀)
    (hg : IsDomainInverse (B + (d.U ω).toLinearMap.comp UnitTorusDomain.subtype) (d.G ω)) :
    d.W ω - d.K = d.K * d.V ω * d.K := by
  rw [hK,W,V,down,down,Complex.ofReal_inv,← smul_sub,double_step hk hg,
    smul_mul_assoc,mul_smul_comm _ K₀,inv_smul_smul₀ (d.nonzero hw),mul_smul_comm]

private theorem shifted_step {T₀ T₁ : Hamiltonian} {W₀ A₀ D₀ U₀ : UnitTorusOperator}
    (hw : 0 < d.w) (hW : IsDomainInverse T₀ W₀) (hA : IsDomainInverse T₁ A₀)
    (h : ∀ u, T₁ u = T₀ u - D₀ (u:UnitTorusL2) + U₀ (u:UnitTorusL2)) :
    d.down A₀ = d.down W₀ + d.down A₀ * d.up D₀ * d.down W₀ -
      d.down A₀ * d.up U₀ * d.down W₀ := by
  have hi := inverse_step (H := d.up D₀ - d.up U₀)
      (d.down_inverse hw hA) (d.down_inverse hw hW) (by
    intro u
    simp only [LinearMap.smul_apply,h,smul_add,smul_sub,ContinuousLinearMap.sub_apply,
      up,ContinuousLinearMap.smul_apply]
    abel)
  rw [mul_sub,sub_mul] at hi
  calc
    _ = d.down W₀ + (d.down A₀ - d.down W₀) := by abel
    _ = _ := by rw [hi]; abel

/-- The two-radius smoothed bound from the unscaled inverses. The only
localization inputs here are the exterior factorizations; no identity
between a perturbed inverse and a free one is assumed. -/
theorem smooth (ω : Ω) {B : Hamiltonian}
    {K₀ J₀ A₀ D₀ U₀ T S X Y : UnitTorusOperator}
    (hw : 0 < d.w) (hK : d.K = d.down K₀) (hJ : d.K' = d.down J₀)
    (hk : IsDomainInverse B K₀)
    (hg : IsDomainInverse (B + (d.U ω).toLinearMap.comp UnitTorusDomain.subtype) (d.G ω))
    (hj : IsDomainInverse (B - D₀.toLinearMap.comp UnitTorusDomain.subtype) J₀)
    (ha : IsDomainInverse (B + (d.U ω).toLinearMap.comp UnitTorusDomain.subtype -
      D₀.toLinearMap.comp UnitTorusDomain.subtype +
      U₀.toLinearMap.comp UnitTorusDomain.subtype) A₀)
    (hx : T.adjoint * (1 + d.down A₀ * d.up D₀) * d.K = X*S)
    (hy : d.K * (1 + d.up D₀ * d.K') * T = S*Y) :
    ‖T.adjoint * (d.R ω-d.K') * T‖ ≤ ‖T.adjoint * (d.R ω-d.down A₀) * T‖ +
      (‖X‖ * ‖S*d.V ω*S‖ * ‖Y‖ +
      ‖T.adjoint * (d.down A₀ * d.up U₀ * d.W ω * (1 + d.up D₀ * d.K')) * T‖) := by
  have h₁ := d.shifted_step (D₀ := D₀) (U₀ := U₀) hw hg ha (fun _ => rfl)
  have h₂ : d.K' = d.K + d.K * d.up D₀ * d.K' := by
    rw [hK,hJ]
    have h := d.shifted_step (D₀ := 0) (U₀ := D₀) hw hj hk (by
      intro u
      rw [ContinuousLinearMap.zero_apply,sub_zero,LinearMap.sub_apply]
      exact (sub_add_cancel _ _).symm)
    rw [show d.up 0 = 0 by rw [up,smul_zero],mul_zero,zero_mul,add_zero] at h
    exact (sub_eq_iff_eq_add.mp h.symm)
  exact short_smooth_bound h₁ h₂ (d.effective_identity ω hw hK hk hg) hx hy

/-- The observation endpoint differs from the w endpoint by -L + E.
The defect is applied only to h, so no small operator norm for E
is needed. -/
theorem expansion (ω : Ω) {B : Hamiltonian} {K₀ L E : UnitTorusOperator}
    {η : UnitTorusL2} (hw : 0 < d.w) (hK : d.K = d.down K₀)
    (hk : IsDomainInverse B K₀)
    (hg : IsDomainInverse (B + (d.U ω).toLinearMap.comp UnitTorusDomain.subtype) (d.G ω))
    (hs : IsDomainInverse (B + (d.U ω).toLinearMap.comp UnitTorusDomain.subtype -
      L.toLinearMap.comp UnitTorusDomain.subtype +
      E.toLinearMap.comp UnitTorusDomain.subtype) (d.S ω))
    (sk : d.K.adjoint = d.K) (sp : d.P.adjoint = d.P) (sr : (d.R ω).adjoint = d.R ω)
    (hl : L*K₀ = d.P) (hc : K₀*d.P = d.P*K₀)
    (hψ : d.K η = d.ψ) (hf : d.f = η - d.P η) :
    Expansion d.K d.P (d.R ω) (d.V ω) d.K' d.f d.ψ (d.W ω η) (d.up E (d.W ω η)) := by
  have h₁ : d.up L*d.K = d.P := by
    rw [hK,up,down,Complex.ofReal_inv,smul_mul_assoc,mul_smul_comm,
      smul_inv_smul₀ (d.nonzero hw),hl]
  have h₂ : d.K*d.P = d.P*d.K := by
    rw [hK,down,smul_mul_assoc,mul_smul_comm,hc]
  apply Expansion.of_inverse d.K' sk sp sr (d.down_inverse hw hg) (d.down_inverse hw hs)
    _ (d.effective_identity ω hw hK hk hg) h₁ h₂ hψ hf
  intro u
  rw [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,smul_add,smul_sub]
  rfl

end Critical.ShortTest.Random

