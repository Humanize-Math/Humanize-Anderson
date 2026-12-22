import Critical.FastInverse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

/-- Fourier diagonal of the inverse, paired over the reals. -/
def entry (e : E₀) (R : Op) := (⟪e,R e⟫_ℂ).re

def displacement (e : E₀) (p : ℝ) (R : Op) := (p:ℂ) • R e - e
def marked (e : E₀) (p : ℝ) (P : Op) := (p:ℂ) • P e
def quadratic (C : Op) (f g : E₀) := (⟪f,C g⟫_ℂ).re
def diagonal (e : E₀) (p : ℝ) (R : Op) := p^2*entry e R-p
def differential (e : E₀) (p : ℝ) (P : Op) := p^2*entry e P

def Symmetric (A : Op) : Prop := ∀ f g, ⟪A f,g⟫_ℂ = ⟪f,A g⟫_ℂ

variable {C R P : Op} {p q l t : ℝ} {e : E₀}

/-- In a bounded realization the same quantities are diagonal
entries of the effective potential and its physical tangent. -/
theorem diagonal_entry {K V : Op} (hK : Symmetric K)
    (hk : K e = ((p⁻¹:ℝ):ℂ) • e) (hp : p ≠ 0) (he : ‖e‖ = 1)
    (h : displacement e p R = K (V e)) : diagonal e p R = entry e V := by
  have hh := congrArg (fun u => (⟪e,u⟫_ℂ).re) h
  simp only [displacement,inner_sub_right,inner_smul_right,← hK _ _,hk,inner_smul_left,
    Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,inner_self_eq_norm_sq_to_K,
    he,one_pow,RCLike.ofReal_one,Complex.one_re] at hh
  rw [diagonal,entry,entry]
  field_simp [hp] at hh
  linear_combination hh

theorem differential_entry {K T : Op} (hK : Symmetric K)
    (hk : K e = ((p⁻¹:ℝ):ℂ) • e) (hp : p ≠ 0)
    (h : marked e p P = K (T e)) : differential e p P = entry e T := by
  have hh := congrArg (fun u => (⟪e,u⟫_ℂ).re) h
  simp only [marked,inner_smul_right,← hK _ _,hk,inner_smul_left,
    Complex.conj_ofReal,Complex.re_ofReal_mul] at hh
  rw [differential,entry,entry]
  field_simp [hp] at hh
  linear_combination hh

theorem entry_deriv {F : ℝ → Op} (e : E₀) (h : HasDerivAt F P t) :
    HasDerivAt (fun u => entry e (F u)) (entry e P) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (((innerSL ℂ e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (((ContinuousLinearMap.apply ℂ E₀ e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h))

theorem quadratic_eq (hR : Symmetric R) (hC : Symmetric C)
    (hc : C e = (l:ℂ) • e) (he : ‖e‖ = 1) :
    quadratic C (displacement e p R) (displacement e p R) =
      p^2*entry e (R*C*R) - 2*p*l*entry e R + l := by
  have h₁ : (⟪R e,e⟫_ℂ).re = (⟪e,R e⟫_ℂ).re := by rw [hR]
  have h₂ : (⟪e,C (R e)⟫_ℂ).re = l*(⟪e,R e⟫_ℂ).re := by
    rw [← hC,hc,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  simp only [quadratic,displacement,map_sub,map_smul,hc,entry,ContinuousLinearMap.mul_apply,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.sub_re,Complex.re_ofReal_mul,inner_self_eq_norm_sq_to_K,he,one_pow,
    RCLike.ofReal_one,Complex.one_re,h₁,h₂]
  rw [hR]
  ring

theorem crossed_eq (hR : Symmetric R) (hP : Symmetric P) (hC : Symmetric C)
    (hc : C e = (l:ℂ) • e) :
    quadratic C (marked e p P) (displacement e p R) +
      quadratic C (displacement e p R) (marked e p P) =
      p^2*(entry e (P*C*R)+entry e (R*C*P)) - 2*p*l*entry e P := by
  simp only [quadratic,marked,displacement,map_sub,map_smul,hc,entry,ContinuousLinearMap.mul_apply,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.sub_re,Complex.re_ofReal_mul,hR _ _,hP _ _]
  rw [← hC,hc,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

end Critical.LinearFlow.Meter

