import Critical.FastEntry
import Critical.FastTransport

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

variable {C R S P Q U : Op} {p q l : ℝ} {e : E₀}

theorem displaced_pair (hS : Symmetric S) (hC : Symmetric C)
    (hc : C e = (l:ℂ) • e) (he : ‖e‖ = 1) :
    quadratic C (displacement e q S) (displacement e p R) =
      q*p*entry e (S*C*R) - q*l*entry e S - p*l*entry e R + l := by
  have h₁ : (⟪S e,e⟫_ℂ).re = (⟪e,S e⟫_ℂ).re := by rw [hS]
  have h₂ : (⟪e,C (R e)⟫_ℂ).re = l*(⟪e,R e⟫_ℂ).re := by
    rw [← hC,hc,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  simp only [quadratic,displacement,map_sub,map_smul,hc,entry,ContinuousLinearMap.mul_apply,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.sub_re,Complex.re_ofReal_mul,inner_self_eq_norm_sq_to_K,he,one_pow,
    RCLike.ofReal_one,Complex.one_re,h₁,h₂]
  rw [hS]
  ring

theorem displaced_marks (hS : Symmetric S) (hQ : Symmetric Q) (hC : Symmetric C)
    (hc : C e = (l:ℂ) • e) :
    quadratic C (marked e q Q) (displacement e p R) +
      quadratic C (displacement e q S) (marked e p P) =
      q*p*(entry e (Q*C*R)+entry e (S*C*P)) - q*l*entry e Q - p*l*entry e P := by
  simp only [quadratic,marked,displacement,map_sub,map_smul,hc,entry,ContinuousLinearMap.mul_apply,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.sub_re,Complex.re_ofReal_mul]
  rw [← hC e (P e),hc,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,hQ,hQ,hS]
  ring

def flux (e : E₀) (p q : ℝ) (C R S : Op) :=
  -quadratic C (displacement e q S) (displacement e p R)

def fluxMark (e : E₀) (p q : ℝ) (C U R S P Q : Op) :=
  -(quadratic C (marked e q Q) (displacement e p R) +
    quadratic C (displacement e q S) (marked e p P) +
    quadratic U (displacement e q S) (displacement e p R))

theorem diagonal_add (hS : Symmetric S) (hC : Symmetric C)
    (hc : C e = ((q-p:ℝ):ℂ) • e) (he : ‖e‖ = 1) (hr : R-S = S*C*R) :
    diagonal e q S = diagonal e p R + flux e p q C R S := by
  rw [diagonal,diagonal,flux,displaced_pair hS hC hc he,← hr]
  simp only [entry,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  ring

theorem differential_add (hS : Symmetric S) (hQ : Symmetric Q) (hC : Symmetric C)
    (hU : Symmetric U) (hc : C e = ((q-p:ℝ):ℂ) • e) (hu : U e = 0)
    (he : ‖e‖ = 1) (hp : P-Q = Q*C*R + S*C*P + S*U*R) :
    differential e q Q = differential e p P + fluxMark e p q C U R S P Q := by
  have h₀ : U e = ((0:ℝ):ℂ) • e := by simp [hu]
  rw [differential,differential,fluxMark,displaced_marks hS hQ hC hc,displaced_pair hS hU h₀ he]
  have hh : entry e P - entry e Q = entry e (Q*C*R)+entry e (S*C*P)+entry e (S*U*R) := by
    have hh := congrArg (entry e) hp
    simpa only [entry,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,
      ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re] using hh
  linear_combination -q*p*hh

/-- Resolvent transport for a marked insertion. The operator U is
the change of the derivative of the screening correction. -/
theorem flux_identity {A : Type*} [Ring A] {R S C U P Q : A}
    (h : R-S = S*C*R) (hQ : Q = transport S C P - S*U*S) :
    P-Q = Q*C*R + S*C*P + S*U*R := by
  have hr : S*(1+C*R) = R := by rw [mul_add,mul_one,← mul_assoc,← h,add_sub_cancel]
  have hz : (1-C*S)*(1+C*R) = 1 := by
    rw [sub_mul,one_mul,mul_assoc C S,hr,add_sub_cancel_right]
  have hx : Q*(1+C*R) = P-S*C*P-S*U*R := by
    rw [hQ,transport,sub_mul,mul_assoc (S*U),hr,mul_assoc ((1-S*C)*P),hz,mul_one,
      sub_mul,one_mul]
  rw [mul_add,mul_one,← mul_assoc] at hx
  rw [show Q*C*R = P-S*C*P-S*U*R-Q by rw [← hx]; abel]
  abel

end Critical.LinearFlow.Meter

