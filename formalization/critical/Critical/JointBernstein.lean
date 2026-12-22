import Critical.JointYoung
import Critical.LowProject
import PAM4D.BoundedKernelHilbertSchmidt

/-! A crude spatial fourth moment from the free graph norm. On each
energy annulus count the retained Fourier modes and apply Parseval
to the source. Splitting at a ratio of sixteen makes the losses
from the fourth power summable. -/
noncomputable section
namespace Critical.Shield.Method.Graph
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable (f : UnitTorusDomain) (s : Finset (Grid 4))

def coef (k : Grid 4) := (torusOperatorFourierBasis 1).repr (f:UnitTorusL2) k

def part : UnitTorusL2 := ∑ k ∈ s, coef f k • torusOperatorMode 1 k

private theorem coefficients :
    ‖part f s‖^2 = ∑ k ∈ s, ‖coef f k‖^2 := by
  have h := (torusOperatorMode_orthonormal 1).inner_sum (coef f) (coef f) s
  change ⟪part f s,part f s⟫_ℂ = _ at h
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine h.trans ?_
  exact Finset.sum_congr rfl fun k _ => by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem pointwise :
    ∀ᵐ x ∂(volume : Measure UnitTorus), ‖part f s x‖ ≤ ∑ k ∈ s, ‖coef f k‖ := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx
    rw [part,Finset.sum_empty,Finset.sum_empty,hx,Pi.zero_apply,norm_zero]
  | insert k t hk ih =>
    have he : part f (Insert.insert k t) = coef f k • torusOperatorMode 1 k + part f t := by
      rw [part,Finset.sum_insert hk]; rfl
    filter_upwards [ih, Lp.coeFn_add (coef f k • torusOperatorMode 1 k) (part f t),
      Lp.coeFn_smul (coef f k) (torusOperatorMode 1 k),torusOperatorMode_coe (L := 1) k]
      with x hx ha hm he'
    rw [he,ha,Pi.add_apply,Finset.sum_insert hk]
    refine (norm_add_le _ _).trans (add_le_add ?_ hx)
    rw [hm,Pi.smul_apply,he',smul_eq_mul,norm_mul]
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]

theorem integrable :
    Integrable (fun x => ‖part f s x‖^4) (volume : Measure UnitTorus) := by
  refine (integrable_const ((∑ k ∈ s, ‖coef f k‖)^4)).mono'
    (((Lp.stronglyMeasurable (part f s)).norm.pow 4).aestronglyMeasurable) ?_
  filter_upwards [pointwise f s] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

private theorem bernstein :
    fourth (part f s) ≤ (s.card:ℝ)*(‖part f s‖^2)^2 := by
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun k => ‖coef f k‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,← coefficients] at h₁
  have hi : Integrable (fun x => ‖part f s x‖^2) (volume : Measure UnitTorus) :=
    (Lp.memLp (part f s)).integrable_norm_pow (p := 2) (by decide)
  refine (integral_mono_ae (integrable f s)
    (hi.const_mul ((s.card:ℝ)*‖part f s‖^2)) ?_).trans_eq ?_
  · filter_upwards [pointwise f s] with x hx
    have h := (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans h₁
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h (sq_nonneg ‖part f s x‖))
  · rw [integral_const_mul,complexL2_integral_norm_sq]
    ring

private theorem high {R : ℝ} (hr : 1 ≤ R)
    (hl : ∀ k ∈ s, R ≤ 1 + frequency k) :
    R^2*‖part f s‖^2 ≤ ‖torusFreeGenerator 1 f‖^2 := by
  rw [coefficients,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) ((torusOperatorMode_orthonormal 1).sum_inner_products_le
    (torusFreeGenerator 1 f))
  intro k hk
  have he := torusFreeGenerator_repr f k
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] at he
  change ⟪torusOperatorMode 1 k,torusFreeGenerator 1 f⟫_ℂ =
    (1+(frequency k:ℂ)) * coef f k at he
  have hp := zero_le_one.trans hr
  rw [he,← Complex.ofReal_one,← Complex.ofReal_add,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (hp.trans (hl k hk)),mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (hl k hk) _) (sq_nonneg _)

theorem annulus {R : ℝ} (hr : 1 ≤ R)
    (hl : ∀ k ∈ s, R ≤ 1 + frequency k)
    (hu : ∀ k ∈ s, 1 + frequency k ≤ 16*R) :
    R^2 * fourth (part f s) ≤ 20736 * ‖torusFreeGenerator 1 f‖^4 := by
  have hs : s ⊆ LowProject.modes (16*R) :=
    fun k hk => LowProject.mem_modes.mpr (by linarith only [hu k hk])
  have hc : (s.card : ℝ) ≤ 81*(16*R)^2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
      (LowProject.modes_card (by linarith only [hr]))
  refine (mul_le_mul_of_nonneg_left ((bernstein f s).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))) (sq_nonneg _)).trans ?_
  have h := pow_le_pow_left₀ (by positivity) (high f s hr hl) 2
  linarith only [h]

end Critical.Shield.Method.Graph
