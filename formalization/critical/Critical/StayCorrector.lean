import Critical.PhysicalStay

/-!
# The two interior correctors in T:stay

All operators and eigenvalues are in units of S = s². The centering
term is subtracted before applying the second Green operator.
No commutation of M or W with the Green operator is needed.
-/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

structure Corrector where
  H₀ : UnitTorusDomain →ₗ[ℂ] UnitTorusL2
  J : UnitTorusOperator
  P : UnitTorusOperator
  M : UnitTorusOperator
  W : UnitTorusOperator
  u : UnitTorusDomain
  eig0 : ℝ
  μ : ℝ
  z : ℝ
  dom : ∀ x, J x ∈ UnitTorusDomain
  green : ∀ x, H₀ ⟨J x, dom x⟩ = x - P x
  eig : H₀ u = (eig0:ℂ) • (u:UnitTorusL2)
  mean : M (u:UnitTorusL2) = (μ:ℂ) • (u:UnitTorusL2)

namespace Corrector
variable (d : Corrector)

def p₁ : UnitTorusL2 := d.J (d.W (d.u:UnitTorusL2))
def y : UnitTorusL2 := d.W d.p₁ - (d.z:ℂ) • (d.u:UnitTorusL2)
def p₂ : UnitTorusL2 := d.J d.y

theorem p₁_domain : d.p₁ ∈ UnitTorusDomain := d.dom _
theorem p₂_domain : d.p₂ ∈ UnitTorusDomain := d.dom _

def p : UnitTorusDomain := d.u + ⟨d.p₁,d.p₁_domain⟩ + ⟨d.p₂,d.p₂_domain⟩
theorem p_coe : (d.p : UnitTorusL2) = (d.u : UnitTorusL2) + d.p₁ + d.p₂ := rfl

def ω : ℝ := d.eig0 - d.μ - d.z

def H : UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  d.H₀ - d.M.toLinearMap.comp UnitTorusDomain.subtype -
    d.W.toLinearMap.comp UnitTorusDomain.subtype

theorem H_apply (v : UnitTorusDomain) :
    d.H v = d.H₀ v - d.M (v:UnitTorusL2) - d.W (v:UnitTorusL2) := rfl

def tail : UnitTorusL2 := d.P (d.W (d.u:UnitTorusL2) + d.y)
def product : UnitTorusL2 := d.W d.p₂
def residual : UnitTorusL2 := d.H d.p - (d.ω:ℂ) • (d.p:UnitTorusL2)

theorem p₁_eq : d.H₀ ⟨d.p₁,d.p₁_domain⟩ =
    d.W (d.u:UnitTorusL2) - d.P (d.W (d.u:UnitTorusL2)) := d.green _

theorem p₂_eq : d.H₀ ⟨d.p₂,d.p₂_domain⟩ = d.y - d.P d.y := d.green _

theorem H₀_p : d.H₀ d.p = (d.eig0:ℂ) • (d.u:UnitTorusL2) +
    d.W (d.u:UnitTorusL2) + d.y - d.tail := by
  rw [p,map_add,map_add,d.eig,d.p₁_eq,d.p₂_eq,tail,map_add]
  abel

/-- Exact cancellation of both orders, including the scalar shift z. -/
theorem residual_eq :
    d.residual = -d.tail - (d.M (d.p₁+d.p₂) + (d.ω:ℂ) • (d.p₁+d.p₂)) - d.product := by
  rw [residual,H_apply,H₀_p,p_coe,ω,Complex.ofReal_sub,Complex.ofReal_sub,y,product]
  simp only [map_add,d.mean,smul_add,sub_smul]
  abel

theorem displacement :
    ‖(d.u:UnitTorusL2)-(d.p:UnitTorusL2)‖ ≤ ‖d.p₁‖+‖d.p₂‖ := by
  rw [p_coe,add_assoc,sub_add_cancel_left,norm_neg]
  exact norm_add_le _ _

theorem displacement_sq :
    ‖(d.u:UnitTorusL2)-(d.p:UnitTorusL2)‖^2 ≤ 2*‖d.p₁‖^2 + 2*‖d.p₂‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) d.displacement 2).trans ?_
  nlinarith only [sq_nonneg (‖d.p₁‖-‖d.p₂‖)]

theorem residual_le :
    ‖d.residual‖ ≤ ‖d.tail‖ + (‖d.M‖+|d.ω|)*(‖d.p₁‖+‖d.p₂‖) + ‖d.product‖ := by
  rw [d.residual_eq]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine add_le_add_left ((norm_add_le _ _).trans ?_) _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add_right (d.M.le_opNorm _) _).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

theorem residual_sq_of_le {L : ℝ} (h : ‖d.M‖ + |d.ω| ≤ L) :
    ‖d.residual‖^2 ≤ 3*‖d.tail‖^2 + 6*L^2*(‖d.p₁‖^2 + ‖d.p₂‖^2) + 3*‖d.product‖^2 := by
  have hr : ‖d.residual‖ ≤ ‖d.tail‖ + L*(‖d.p₁‖+‖d.p₂‖) + ‖d.product‖ :=
    d.residual_le.trans (add_le_add_right
      (add_le_add_left (mul_le_mul_of_nonneg_right h (add_nonneg (norm_nonneg d.p₁) (norm_nonneg d.p₂))) _) _)
  have hs (x y z : ℝ) : (x+y+z)^2 ≤ 3*x^2 + 3*y^2 + 3*z^2 := by
    linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans ((hs _ _ _).trans ?_)
  rw [mul_pow]
  linarith only [mul_nonneg (sq_nonneg L) (sq_nonneg (‖d.p₁‖-‖d.p₂‖))]

theorem residual_sq :
    ‖d.residual‖^2 ≤ 3*‖d.tail‖^2 +
      6*(‖d.M‖+|d.ω|)^2*(‖d.p₁‖^2 + ‖d.p₂‖^2) + 3*‖d.product‖^2 :=
  d.residual_sq_of_le le_rfl

theorem omega_lower {G : ℝ} (h : 2*G + |d.eig0| + |d.z| ≤ |d.μ|) :
    2*G ≤ |d.ω| := by
  have hb : |d.μ| ≤ |d.eig0| + |d.ω| + |d.z| := by
    calc
      _ = |d.eig0 - d.ω - d.z| := by rw [ω]; ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
  linarith only [h,hb]

theorem omega_upper : |d.ω| ≤ |d.eig0| + |d.μ| + |d.z| :=
  (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)

/-- At first contact the mean multiplier of a low wave can differ
slightly from the constant multiplier. -/
theorem omega_contact {A q μ₀ : ℝ} (h : A*q ≤ |μ₀|)
    (he : |d.μ-μ₀| + |d.eig0| + |d.z| ≤ A*q/2) :
    2*(A*q/4) ≤ |d.ω| := by
  have hm : |μ₀| ≤ |d.μ| + |d.μ-μ₀| := by
    simpa only [sub_sub_cancel] using abs_sub d.μ (d.μ-μ₀)
  apply d.omega_lower
  linarith only [hm,h,he]

/-- The spectral residual needed by the Fourier version of the exit estimate. -/
theorem spectral {v : UnitTorusL2} {e : ℝ}
    (hv : ∀ x : UnitTorusDomain, ⟪v,d.H x⟫_ℂ = (e:ℂ) * ⟪v,(x:UnitTorusL2)⟫_ℂ) :
    ((e:ℂ) - (d.ω:ℂ))*⟪v,(d.p:UnitTorusL2)⟫_ℂ = ⟪v,d.residual⟫_ℂ := by
  rw [residual,inner_sub_right,hv,inner_smul_right,sub_mul]

end Corrector
end Critical.Stay
