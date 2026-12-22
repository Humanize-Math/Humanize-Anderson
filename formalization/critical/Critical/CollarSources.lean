import Critical.CollarResidual
import Critical.CollarOperator

/-! Scale of the residual produced by the refreshed inverse.
Only a norm of the refreshed inverse on the enlarged region enters.
This norm is fixed before the displacement is integrated. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {M H A' B' : Readout.Hamiltonian} {χ : Cut} {a K U : ℝ}

def charge (C K U : ℝ) := (2*K*Real.sqrt (1+C)+2)*U

theorem incoming (r : Zone M P t C) (ht : 0 < t) (hc : 0 ≤ C)
    (hu : t ≤ U) (hp : ‖P‖ ≤ 1) (hi : IsDomainInverse M R) (hr : ‖P*R‖ ≤ U)
    (f : UnitTorusL2) :
    let u : UnitTorusDomain := ⟨_,hi.inDomain f⟩
    energy M t (r.cut u) ≤ (1+C)*(U*‖f‖)^2 := by
  intro u
  have he : M u = f := hi.apply_inverse f
  have h₀ : ‖P u‖ ≤ U*‖f‖ := ((P*R).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have h₁ : ‖(r.cut (r.cut u):UnitTorusL2)‖ ≤ U*‖f‖ :=
    (r.bound _).trans (((P.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp)).trans ((r.bound _).trans h₀))
  have h := r.ims u
  rw [he] at h
  refine h.trans ?_
  rw [add_mul,one_mul,sq (U*‖f‖)]
  have hu₀ := ht.trans_le hu
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans_eq (sq _)) hc)
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    ht.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) h₁ (norm_nonneg _)
    (by positivity)

theorem forcing (r : Zone M P t C) (d : Zone A P t C)
    (h : Agreement d M H χ a K) (he : ∀ u, diag H u = energy M t u)
    (hd : d.cut = r.cut) (ht : 0 < t) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (ha : 0 ≤ a) (hb : t*a ≤ 1) (hu : t ≤ U)
    (hp : ‖P‖ ≤ 1) (hi : IsDomainInverse M R) (hr : ‖P*R‖ ≤ U)
    (f : UnitTorusL2) :
    d.Source (f-A (χ ⟨_,hi.inDomain f⟩)) (charge C K U*‖f‖) := by
  let u : UnitTorusDomain := ⟨_,hi.inDomain f⟩
  have he' : M u = f := hi.apply_inverse f
  have hu₀ := ht.trans_le hu
  have h₁ : Real.sqrt (diag H (d.cut u)) ≤ Real.sqrt (1+C)*(U*‖f‖) := by
    rw [hd,he]
    refine (Real.sqrt_le_sqrt (incoming r ht hc hu hp hi hr f)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have h₂ : ‖P u‖ ≤ U*‖f‖ := ((P*R).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have h₃ : t*‖M u‖ ≤ U*‖f‖  := by rw [he']; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have he₀ := h.source ht ha hb hk u (L := charge C K U*‖f‖) (by
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*K))
      (add_le_add h₃ h₂)).trans_eq ?_
    unfold charge
    ring)
  rwa [he'] at he₀

theorem controls (r : Zone M P t C) (d : Zone A P t C) (e : Zone B P t C)
    (d' : Zone A' P t C) (e' : Zone B' P t C)
    (h : Agreement d M H χ a K) (h' : Agreement d' M H χ a K)
    (he : ∀ u, diag H u = energy M t u)
    (hd : d.cut = r.cut) (hd' : d'.cut = r.cut)
    (g : Dual A B) (g' : Dual A' B') (hz : d.cut = e.cut) (hz' : d'.cut = e'.cut)
    (ht : 0 < t) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (ha : 0 ≤ a) (hb : t*a ≤ 1) (hu : t ≤ U)
    (hp : ‖P‖ ≤ 1) (hi : IsDomainInverse M R) (hr : ‖P*R‖ ≤ U) :
    Sources e e' A A' (charge C K U) := by
  intro f
  refine ⟨χ ⟨_,hi.inDomain f⟩, (h.local_eq _).trans (h'.local_eq _).symm,?_,?_⟩
  · exact e.transfer d g.flip hz.symm (forcing r d h he hd ht hc hk ha hb hu hp hi hr f)
  · exact e'.transfer d' g'.flip hz'.symm (forcing r d' h' he hd' ht hc hk ha hb hu hp hi hr f)

end Critical.Collar
