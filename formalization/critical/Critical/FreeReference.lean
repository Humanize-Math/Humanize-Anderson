import Critical.ReadoutLine
import FixedMass.ScaleResolvent

/-! A scalar multiple of the Laplacian plus an arbitrary bounded
perturbation, on the true Fourier domain. The scaled short Green
operator at a suitable heat time provides the reference inverse in
the continuation argument. -/
noncomputable section
namespace Critical.Readout
open FixedMass PAM4D
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

structure Principal (T : Hamiltonian) where
  c : ℝ
  pos : 0 < c
  V : Operator
  lowerOrder : ∀ u, T u = (c:ℂ) • bareDomainOperator 1 u + V (u:UnitTorusL2)

variable {T A : Hamiltonian} {R : Operator} {a : ℝ}

theorem scaled_inverse (h : IsDomainInverse A R) {s : ℂ} (hs : s ≠ 0) :
    IsDomainInverse (s • A) (s⁻¹ • R) := by
  have hd (f : UnitTorusL2) : (s⁻¹ • R) f ∈ UnitTorusDomain :=
    UnitTorusDomain.smul_mem _ (h.inDomain f)
  refine ⟨hd,?_,?_⟩
  · intro f
    change s • A (s⁻¹ • (⟨R f,h.inDomain f⟩ : UnitTorusDomain)) = f
    rw [map_smul,h.apply_inverse,smul_inv_smul₀ hs]
  · intro f
    change s⁻¹ • R (s • A f) = _
    rw [map_smul,h.inverse_apply,inv_smul_smul₀ hs]

namespace Principal
variable (p : Principal T)

def add (B : Operator) :
    Principal (T + B.toLinearMap.comp UnitTorusDomain.subtype) where
  c := p.c
  pos := p.pos
  V := p.V + B
  lowerOrder u := by
    change T u + B (u:UnitTorusL2) = _
    rw [p.lowerOrder,add_assoc,ContinuousLinearMap.add_apply]

def reference (a : ℝ) (ha : 0 < a) : Hamiltonian :=
  (p.c:ℂ) • regularizedFree 1 (p.c*a) zero_lt_one (mul_pos p.pos ha)

def green (a : ℝ) (ha : 0 < a) : Operator :=
  (p.c:ℂ)⁻¹ • cutoffGreen 1 (p.c*a) zero_lt_one (mul_pos p.pos ha)

theorem inverse (ha : 0 < a) : IsDomainInverse (p.reference a ha) (p.green a ha) :=
  scaled_inverse (cutoffGreen_isDomainInverse _ _) (Complex.ofReal_ne_zero.mpr p.pos.ne')

def shift (a : ℝ) (ha : 0 < a) : Operator :=
  p.V - (p.c:ℂ) • freeCorrection 1 (p.c*a) zero_lt_one (mul_pos p.pos ha)

theorem identity (ha : 0 < a) (u : UnitTorusDomain) :
    T u = p.reference a ha u + p.shift a ha (u:UnitTorusL2) := by
  rw [p.lowerOrder]
  simp only [reference,shift,regularizedFree,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_add]
  abel

theorem lower (ha : 0 < a) (u : UnitTorusDomain) :
    ‖(u:UnitTorusL2)‖^2 ≤ a*(⟪p.reference a ha u,(u:UnitTorusL2)⟫_ℂ).re := by
  have hc := mul_pos p.pos ha
  have h := mul_le_mul_of_nonneg_left (regularizedFree_re_inner_ge zero_lt_one hc u) hc.le
  rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul] at h
  rw [reference,LinearMap.smul_apply,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    ← inner_conj_symm,Complex.conj_re,← mul_assoc,mul_comm a]
  exact h

include p in
theorem solve (ha : 0 < a)
    (h : ∀ u : UnitTorusDomain, ‖(u:UnitTorusL2)‖^2 ≤ a*(⟪T u,(u:UnitTorusL2)⟫_ℂ).re) :
    ∃ S, IsDomainInverse T S ∧ ‖S‖ ≤ a := by
  have h₀ : Coercive (p.reference a ha) a 0 := by
    intro u
    simpa only [zero_mul,add_zero] using p.lower ha u
  have h₁ : Coercive T a 0 := by
    intro u
    simpa only [zero_mul,add_zero] using h u
  simpa only [abs_zero,add_zero,abs_of_pos ha] using
    Coercive.solve h₀ h₁ (p.inverse ha) (p.identity ha)

end Principal
end Critical.Readout
