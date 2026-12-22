import Critical.StayTerms
import Critical.StayReflect
import Critical.StaySeries
import PAM4D.BoundedKernelHilbertSchmidt

/-!
# Fourth cumulant and the two surviving pairings in the first-contact estimate

The random Fourier entries are centered by subtracting the mean operator.
Subtracting the mean of their product then cancels one of the three pairings.
Translation covariance of the sample forces the other pairings to lie on
the diagonal and its reflection about the midpoint of the two outer modes.
-/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g c D : ℝ} {a : Source Q d S} {k : Grid 4}

def cross (a : Source Q d S) (p q r s : Grid 4) : ℂ :=
  ∫ x, conj (a.coeff p q x) * a.coeff r s x ∂(Q : Measure Ω)

/-- Fourth joint cumulant of the centered matrix entries with the first
two entries conjugated. The last two products correspond to the two
possible pairings across the quadratic factors. -/
def connected (a : Source Q d S) (k l i j : Grid 4) : ℂ :=
  (∫ x, conj (a.pair k l i x) * a.pair k l j x ∂(Q : Measure Ω)) -
  conj (∫ x, a.pair k l i x ∂(Q : Measure Ω)) * (∫ x, a.pair k l j x ∂(Q : Measure Ω)) -
  a.cross l i l j * a.cross i k j k - a.cross l i j k * a.cross i k l j

structure Wick (a : Source Q d S) (g c D : ℝ) (k : Grid 4) : Prop where
  cpos : 0 < c
  large : 1 ≤ D
  second : ∀ p q, (∫ x, ‖a.coeff p q x‖^2 ∂(Q : Measure Ω)) ≤
    Real.sqrt D*g^2*S^2*pairWeight c S a.G p*pairWeight c S a.G q
  fourth : ∀ l i j, Integrable (fun x => conj (a.pair k l i x) * a.pair k l j x)
    (Q : Measure Ω)
  cumulant : ∀ l i j, ‖a.connected k l i j‖ ≤
    D*g^(63/16:ℝ)*S^6*pairWeight c S a.G l*pairWeight c S a.G i*pairWeight c S a.G j

private theorem wick_square (a : Source Q d S) :
    Integrable (fun x => ‖a.W x‖^2) (Q : Measure Ω) := by
  have hm := Readout.RandomPrincipal.measurable_norm a.W
    (fun u => a.W_apply (f := fun _ => u) measurable_const)
  refine ((a.square.add (integrable_const (‖a.M‖^2))).const_mul 2).mono'
    (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖potential d S x - a.M‖^2 ≤ 2 * (‖potential d S x‖^2 + ‖a.M‖^2)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖potential d S x‖ - ‖a.M‖)]

theorem wick_pair_integrable (a : Source Q d S) (k l i : Grid 4) :
    Integrable (a.pair k l i) (Q : Measure Ω) :=
  a.wick_square.mono' (a.pair_meas k l i).aestronglyMeasurable
    (.of_forall fun x => a.pair_bound k l i x)

private theorem coeff_sq (a : Source Q d S) (p q : Grid 4) :
    Integrable (fun x => ‖a.coeff p q x‖^2) (Q : Measure Ω) := by
  refine a.wick_square.mono' ((a.coeff_meas q p).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (a.coeff_le q p x) 2

private theorem cross_cs (a : Source Q d S) (p q r s : Grid 4) :
    ‖a.cross p q r s‖^2 ≤ (∫ x, ‖a.coeff p q x‖^2 ∂(Q : Measure Ω)) *
      (∫ x, ‖a.coeff r s x‖^2 ∂(Q : Measure Ω)) := by
  have hm (i j) : MemLp (a.coeff i j) 2 (Q : Measure Ω) :=
    (memLp_two_iff_integrable_sq_norm (a.coeff_meas j i).aestronglyMeasurable).mpr
      (a.coeff_sq i j)
  let v (i j) := (hm i j).toLp (a.coeff i j)
  have he (i j) : (∫ x, ‖a.coeff i j x‖^2 ∂(Q : Measure Ω)) = ‖v i j‖^2 := by
    rw [← complexL2_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(hm i j).coeFn_toLp] with x hx
    simp only [v,hx]
  have hc : a.cross p q r s = ⟪v p q,v r s⟫_ℂ := by
    rw [cross,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hm p q).coeFn_toLp,(hm r s).coeFn_toLp] with x hx hy
    simp only [v,hx,hy,RCLike.inner_apply,mul_comm]
  rw [hc,he,he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private theorem unit_phase (z : UnitTorus) (p : Grid 4) :
    torusTranslationIsometry z (torusOperatorMode 1 p) =
      conj (torusOperatorModeFn 1 p z) • torusOperatorMode 1 p := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [repr_shift,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  by_cases hl : l = p
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

private theorem phase_add (p q : Grid 4) (z : UnitTorus) :
    torusOperatorModeFn 1 (p+q) z = torusOperatorModeFn 1 p z * torusOperatorModeFn 1 q z := by
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,
    fourier_add,Finset.prod_mul_distrib]

private theorem coeff_shift (a : Source Q d S) (hc : Covariant Q d) (z : UnitTorus)
    (x y : Ω) (hy : ∀ u, d.V y (torusTranslationIsometry z u) =
      torusTranslationIsometry z (d.V x u)) (p q : Grid 4) :
    conj (torusOperatorModeFn 1 q z) * a.coeff p q y =
      conj (torusOperatorModeFn 1 p z) * a.coeff p q x := by
  have ht (u) : a.W y (torusTranslationIsometry z u) = torusTranslationIsometry z (a.W x u) := by
    simp only [W,ContinuousLinearMap.sub_apply,potential,ContinuousLinearMap.smul_apply,
      hy,a.mean_shift hc,map_sub,map_smul]
  have he := congrArg (fun v => (torusOperatorFourierBasis 1).repr v p)
    (ht (torusOperatorMode 1 q))
  dsimp only at he
  rw [repr_shift,unit_phase,map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    mul_comm _ (conj (torusOperatorModeFn 1 p z))] at he
  exact he

theorem cross_zero (a : Source Q d S) (hc : Covariant Q d) {p q r s : Grid 4}
    (hne : p+s ≠ q+r) : a.cross p q r s = 0 := by
  have hn : ∃ z : UnitTorus, torusOperatorModeFn 1 (p+s) z ≠ torusOperatorModeFn 1 (q+r) z := by
    by_contra! hh
    apply hne
    apply (torusOperatorMode_orthonormal 1).linearIndependent.injective
    apply Lp.ext
    filter_upwards [torusOperatorMode_coe (L := 1) (p+s),torusOperatorMode_coe (L := 1) (q+r)]
      with z hp hq
    rw [hp,hq,hh]
  obtain ⟨z,hz⟩ := hn
  obtain ⟨π,hl,hr,ht⟩ := hc z
  let F (x : Ω) := a.coeff q p x * a.coeff r s x
  have hm : Measurable F := (a.coeff_meas p q).mul (a.coeff_meas s r)
  have h₁ : a.cross p q r s = ∫ x, F x ∂(Q : Measure Ω) := by
    unfold cross
    apply integral_congr_ae
    filter_upwards with x
    simp only [F,coeff,inner_conj_symm,a.symmetric]
  have hr' : a.cross p q r s = ∫ x, F x.2 ∂π := by
    rw [h₁,← hr]
    exact integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable
  have hl' : a.cross p q r s = ∫ x, F x.1 ∂π := by
    rw [h₁,← hl]
    exact integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable
  have he : conj (torusOperatorModeFn 1 (p+s) z) * a.cross p q r s =
      conj (torusOperatorModeFn 1 (q+r) z) * a.cross p q r s := by
    conv_lhs => rw [hr',← integral_const_mul]
    conv_rhs => rw [hl',← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp only [F,phase_add,map_mul]
    rw [mul_mul_mul_comm,a.coeff_shift hc z x.1 x.2 hx q p,
      a.coeff_shift hc z x.1 x.2 hx r s,mul_mul_mul_comm]
  exact (mul_eq_mul_right_iff.mp he).resolve_left (fun h =>
    hz (by simpa only [starRingEnd_self_apply] using congrArg conj h))

namespace Wick

theorem of_bounded (hc : 0 < c) (hd : 1 ≤ D) {B : ℝ} (hb : ∀ x, ‖a.W x‖ ≤ B)
    (second : ∀ p q, (∫ x, ‖a.coeff p q x‖^2 ∂(Q : Measure Ω)) ≤
      Real.sqrt D*g^2*S^2*pairWeight c S a.G p*pairWeight c S a.G q)
    (cumulant : ∀ l i j, ‖a.connected k l i j‖ ≤
      D*g^(63/16:ℝ)*S^6*pairWeight c S a.G l*pairWeight c S a.G i*pairWeight c S a.G j) :
    Wick a g c D k := by
  refine ⟨hc,hd,second,?_,cumulant⟩
  intro l i j
  have hconj : Measurable (fun z : ℂ => conj z) := continuous_star.measurable
  have hm : Measurable (fun x => conj (a.pair k l i x) * a.pair k l j x) :=
    (hconj.comp (a.pair_meas k l i)).mul (a.pair_meas k l j)
  refine (integrable_const (B^2 * B^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul,RCLike.norm_conj]
  have hx (n) := (a.pair_bound k l n x).trans (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
  exact mul_le_mul (hx i) (hx j) (norm_nonneg _) (sq_nonneg _)

variable (h : Wick a g c D k)
include h

theorem variance (hg : 0 < g) (hs : 0 < S) :
    Variance Q (fun x => a.W x (torusOperatorMode 1 k))
      (fun j => D*g^2*S^2*pairWeight c S a.G j) := by
  constructor
  · intro j
    simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    exact a.coeff_sq j k
  intro j
  simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  have hd : 0 ≤ D := le_trans zero_le_one h.large
  have hD : Real.sqrt D ≤ D := (Real.sqrt_le_iff.mpr ⟨hd,by nlinarith [h.large]⟩)
  have hj : 0 < pairWeight c S a.G j := Real.exp_pos _
  refine (h.second j k).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (pairWeight_le h.cpos a.cube hs k)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
      (sq_nonneg _)) hj.le

private theorem centered (l i j : Grid 4) :
    Integrable (fun x => conj (centeredPair Q (a.pair k l) i x) *
      centeredPair Q (a.pair k l) j x) (Q : Measure Ω) ∧
    (∫ x, conj (centeredPair Q (a.pair k l) i x) * centeredPair Q (a.pair k l) j x
      ∂(Q : Measure Ω)) =
      (∫ x, conj (a.pair k l i x) * a.pair k l j x ∂(Q : Measure Ω)) -
      conj (∫ x, a.pair k l i x ∂(Q : Measure Ω)) * (∫ x, a.pair k l j x ∂(Q : Measure Ω)) := by
  let X := a.pair k l i
  let Y := a.pair k l j
  let m := ∫ x, X x ∂(Q : Measure Ω)
  let n := ∫ x, Y x ∂(Q : Measure Ω)
  have hconj : Measurable (fun z : ℂ => conj z) := continuous_star.measurable
  have hi : Integrable (fun x => conj (X x)) (Q : Measure Ω) :=
    (a.wick_pair_integrable k l i).norm.mono'
      (hconj.comp (a.pair_meas k l i)).aestronglyMeasurable
      (.of_forall fun x => (RCLike.norm_conj (X x)).le)
  have hj : Integrable Y (Q : Measure Ω) := a.wick_pair_integrable k l j
  have hr : Integrable (fun x => conj (X x) * Y x) (Q : Measure Ω) := h.fourth l i j
  have hy : Integrable (fun x => Y x - n) (Q : Measure Ω) := hj.sub (integrable_const n)
  have hh (x : Ω) : conj (centeredPair Q (a.pair k l) i x) * centeredPair Q (a.pair k l) j x =
      (conj (X x) * Y x - conj (X x) * n) - conj m * (Y x - n) := by
    change conj (X x - m) * (Y x - n) = _
    rw [map_sub]
    ring
  simp_rw [hh]
  have hi' : Integrable (fun x => conj (X x) * Y x - conj (X x) * n) (Q : Measure Ω) :=
    hr.sub (hi.mul_const n)
  refine ⟨hi'.sub (hy.const_mul _),?_⟩
  rw [integral_sub hi' (hy.const_mul _),integral_sub hr (hi.mul_const n),
    integral_mul_const,integral_const_mul,integral_conj,integral_sub hj (integrable_const n),
    integral_const,measureReal_univ_eq_one,one_smul]
  change _ - conj m * (n - n) = _
  rw [sub_self,mul_zero,sub_zero]

theorem integrable (l i j : Grid 4) :
    Integrable (fun x => conj (centeredPair Q (a.pair k l) i x) *
      centeredPair Q (a.pair k l) j x) (Q : Measure Ω) :=
  (h.centered l i j).1

theorem expansion (l i j : Grid 4) :
    (∫ x, conj (centeredPair Q (a.pair k l) i x) * centeredPair Q (a.pair k l) j x
      ∂(Q : Measure Ω)) = a.cross l i l j * a.cross i k j k +
        a.cross l i j k * a.cross i k l j + a.connected k l i j := by
  rw [(h.centered l i j).2,connected]
  ring

private def limit (G : KineticMatrix) (g c S D : ℝ) (p q : Grid 4) :=
  Real.sqrt D*g^2*S^2*pairWeight c S G p*pairWeight c S G q

private theorem cross_bound (p q r s : Grid 4) :
    ‖a.cross p q r s‖^2 ≤ limit a.G g c S D p q * limit a.G g c S D r s := by
  refine (a.cross_cs p q r s).trans (mul_le_mul (h.second p q) (h.second r s)
    (integral_nonneg (fun _ => sq_nonneg _)) ?_)
  exact (integral_nonneg (fun _ => sq_nonneg _)).trans (h.second p q)

private theorem pairing (p q r s t u v w : Grid 4) {C : ℝ} (hc : 0 ≤ C)
    (he : (limit a.G g c S D p q * limit a.G g c S D r s) *
      (limit a.G g c S D t u * limit a.G g c S D v w) = C^2) :
    ‖a.cross p q r s * a.cross t u v w‖ ≤ C := by
  apply le_of_sq_le_sq _ hc
  rw [norm_mul,mul_pow,← he]
  exact mul_le_mul (h.cross_bound p q r s) (h.cross_bound t u v w) (sq_nonneg _)
    ((sq_nonneg _).trans (h.cross_bound p q r s))

/-- The diagonal pairing, the reflected pairing and the connected contribution
are estimated separately before summation over the two inner frequencies. -/
theorem bound (hc : Covariant Q d) (hg : 0 < g) (hs : 0 < S) (l i j : Grid 4) :
    (∫ x, conj (centeredPair Q (a.pair k l) i x) * centeredPair Q (a.pair k l) j x
      ∂(Q : Measure Ω)).re ≤ D*g^4*S^4*pairWeight c S a.G l*pairMajor c S g a.G k l i j := by
  let w := pairWeight c S a.G
  let B := D*g^4*S^4*w l*w i*w j
  let C := (Real.sqrt D)^2*g^4*S^4*w l*w i*w j*w k
  have hd : 0 ≤ D := le_trans zero_le_one h.large
  have hb : 0 ≤ B := by unfold B w pairWeight; positivity
  have hc' : 0 ≤ C := by unfold C w pairWeight; positivity
  have hh : C ≤ B := by
    unfold C
    rw [Real.sq_sqrt hd]
    exact mul_le_of_le_one_right hb (pairWeight_le h.cpos a.cube hs k)
  have h₁ : (a.cross l i l j * a.cross i k j k).re ≤ B * (if i = j then 1 else 0 : ℝ) := by
    by_cases hij : i = j
    · rw [if_pos hij,mul_one]
      refine (Complex.re_le_norm _).trans ((h.pairing l i l j i k j k hc' ?_).trans hh)
      unfold limit C w
      ring
    · have hne : l+j ≠ i+l := fun he => hij (add_left_cancel
        ((add_comm l i).trans he.symm))
      rw [a.cross_zero hc hne,zero_mul,Complex.zero_re,if_neg hij,mul_zero]
  have h₂ : (a.cross l i j k * a.cross i k l j).re ≤
      B * (if i = l+k-j then 1 else 0 : ℝ) := by
    by_cases hij : i = l+k-j
    · rw [if_pos hij,mul_one]
      refine (Complex.re_le_norm _).trans ((h.pairing l i j k i k l j hc' ?_).trans hh)
      unfold limit C w
      ring
    · have hne : l+k ≠ i+j := fun he => hij (eq_sub_iff_add_eq.mpr he.symm)
      rw [a.cross_zero hc hne,zero_mul,Complex.zero_re,if_neg hij,mul_zero]
  have h₃ : (a.connected k l i j).re ≤ B*S^2*g^(-1/16:ℝ) := by
    have he : g^(63/16:ℝ) = g^4*g^(-1/16:ℝ) := by
      rw [← Real.rpow_natCast g 4,← Real.rpow_add hg]
      norm_num
    refine ((Complex.re_le_norm _).trans (h.cumulant l i j)).trans_eq ?_
    unfold B w
    rw [he]
    ring
  rw [h.expansion l i j,Complex.add_re,Complex.add_re]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  unfold B w pairMajor
  ring


end Wick

end Critical.Stay.Source
