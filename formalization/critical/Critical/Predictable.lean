import Critical.RealAverage
import FixedMass.IndependentCells
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Truncating the score of the translated masks, §5.1

Order the original Gaussian coordinate first and the translated white
noise coordinates chronologically. Individual variances can be random
functions of the past. Only the accumulated variance must have a
deterministic upper bound. The proof uses a compensated exponential.
-/
noncomputable section
namespace Critical.Predictable
open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {V : ℕ → Ω → ℝ≥0} {B : ℝ≥0}

def total (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range k, X j ω

def variance (V : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range k, (V j ω : ℝ)

def compensated (X : ℕ → Ω → ℝ) (V : ℕ → Ω → ℝ≥0) (s : ℝ) (k : ℕ) (ω : Ω) :=
  exp (s * total X k ω - variance V k ω * s^2 / 2)

/-- Conditional Gaussian MGF of the j-th increment given the earlier
history. In particular the insertion decision need not be independent
of these increments. -/
structure Increments (μ : Measure Ω) (n : ℕ) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (V : ℕ → Ω → ℝ≥0) : Prop where
  adapted : ∀ j < n, Measurable[ℱ (j+1)] (X j)
  predictable : ∀ j < n, Measurable[ℱ j] (fun ω => (V j ω : ℝ))
  gaussian : ∀ j < n, ∀ s : ℝ,
    μ[fun ω => exp (s * X j ω) | ℱ j] =ᵐ[μ] fun ω => exp ((V j ω:ℝ)*s^2/2)

namespace Increments
variable (q : Increments μ n ℱ X V)

include q
omit [IsProbabilityMeasure μ] in
theorem measurable_total {k : ℕ} (hk : k ≤ n) :
    Measurable[ℱ k] (total X k) := by
  refine Finset.measurable_sum _ fun j hj => ?_
  have h := mem_range.mp hj
  exact (q.adapted j (h.trans_le hk)).mono (ℱ.mono h) le_rfl

omit [IsProbabilityMeasure μ] in
theorem measurable_variance {k j : ℕ} (hk : k ≤ n) (hj : k ≤ j+1) :
    Measurable[ℱ j] (variance V k) := by
  refine Finset.measurable_sum _ fun i hi => ?_
  have h := mem_range.mp hi
  exact (q.predictable i (h.trans_le hk)).mono (ℱ.mono (by omega)) le_rfl

theorem integrable_one {j : ℕ} (hj : j < n) (s : ℝ) :
    Integrable (fun ω => exp (s * X j ω)) μ := by
  by_contra h
  have he := q.gaussian j hj s
  rw [condExp_of_not_integrable h] at he
  obtain ⟨ω,hω⟩ := he.exists
  exact (exp_pos _).ne' hω.symm

theorem integrable_total {k : ℕ} (hk : k ≤ n) (s : ℝ) :
    Integrable (fun ω => exp (s * total X k ω)) μ := by
  induction k generalizing s with
  | zero => simp [total]
  | succ k ih =>
    have hm := (q.measurable_total hk).mono (ℱ.le _) le_rfl
    refine ((ih (by omega) (2*s)).add (q.integrable_one hk (2*s))).mono'
      (measurable_const.mul hm).exp.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, Pi.add_apply]
    have he : total X (k+1) ω = total X k ω + X k ω := sum_range_succ _ _
    rw [he,mul_add,exp_add,mul_assoc,mul_assoc, two_mul,two_mul,exp_add,exp_add]
    nlinarith [sq_nonneg (exp (s * total X k ω) - exp (s * X k ω))]

theorem integrable_compensated {k : ℕ} (hk : k ≤ n) (s : ℝ) :
    Integrable (compensated X V s k) μ := by
  have hm := (q.measurable_total hk).mono (ℱ.le _) le_rfl
  have hv := (q.measurable_variance hk (Nat.le_succ k)).mono (ℱ.le _) le_rfl
  have hc : Measurable (compensated X V s k) :=
    ((measurable_const.mul hm).sub ((hv.mul_const _).div_const _)).exp
  refine (q.integrable_total hk s).mono' hc.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [compensated,Real.norm_of_nonneg (exp_pos _).le]
  have hh : 0 ≤ variance V k ω := sum_nonneg fun _ _ => NNReal.coe_nonneg _
  exact exp_le_exp.mpr (sub_le_self _ (by positivity))

theorem step {k : ℕ} (hk : k < n) (s : ℝ) :
    (∫ ω, compensated X V s (k+1) ω ∂μ) = ∫ ω, compensated X V s k ω ∂μ := by
  let F (ω : Ω) := exp (s*total X k ω - variance V (k+1) ω*s^2/2)
  let G (ω : Ω) := exp (s*X k ω)
  have hf : Measurable[ℱ k] F :=
    ((measurable_const.mul (q.measurable_total hk.le)).sub
      (((q.measurable_variance hk (j := k) le_rfl).mul_const _).div_const _)).exp
  have he : compensated X V s (k+1) = F * G := by
    funext ω
    simp only [compensated,total,F,G,Pi.mul_apply,sum_range_succ,← exp_add]
    congr 1
    ring
  have hi := q.integrable_compensated hk s
  rw [he] at hi ⊢
  rw [← integral_condExp (μ := μ) (f := F*G) (ℱ.le k)]
  refine integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left
    hf.stronglyMeasurable hi (q.integrable_one hk s)).trans ?_)
  filter_upwards [q.gaussian k hk s] with ω hω
  change F ω * (μ[fun ω => exp (s*X k ω) | ℱ k]) ω = _
  rw [hω]
  simp only [F,compensated,variance,sum_range_succ,← exp_add]
  congr 1
  ring

theorem unit_expectation {k : ℕ} (hk : k ≤ n) (s : ℝ) :
    (∫ ω, compensated X V s k ω ∂μ) = 1 := by
  induction k with
  | zero => simp [compensated,total,variance]
  | succ k ih => exact (q.step hk s).trans (ih (by omega))

theorem subgaussian (hv : ∀ᵐ ω ∂μ, variance V n ω ≤ (B:ℝ)) :
    HasSubgaussianMGF (total X n) B μ := by
  refine ⟨q.integrable_total le_rfl,fun s => ?_⟩
  refine (integral_mono_ae (q.integrable_total le_rfl s)
    ((q.integrable_compensated le_rfl s).mul_const (exp (B*s^2/2))) ?_).trans_eq ?_
  · filter_upwards [hv] with ω hω
    rw [compensated,← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hω (sq_nonneg s)])
  · rw [integral_mul_const,q.unit_expectation le_rfl,one_mul]

theorem tail (hv : ∀ᵐ ω ∂μ, variance V n ω ≤ (B:ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |total X n ω|} ≤ 2 * exp (-(a^2)/(2*(B:ℝ))) :=
  FixedMass.subGaussian_abs_tail (q.subgaussian hv) ha

theorem moments (hv : ∀ᵐ ω ∂μ, variance V n ω ≤ (B:ℝ)) (s : ℝ) :
    Integrable (fun ω => exp (s*total X n ω)) μ ∧
      (∫ ω, exp (s*total X n ω) ∂μ) ≤ exp ((B:ℝ)*s^2/2) :=
  ⟨q.integrable_total le_rfl s,(q.subgaussian hv).mgf_le s⟩

end Increments

def discarded (A x : ℝ) := if A < |x| then |x| else 0

theorem discarded_nonneg (A x : ℝ) : 0 ≤ discarded A x := by
  unfold discarded
  split <;> simp

theorem discarded_measurable (A : ℝ) : Measurable (discarded A) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
    measurable_id.abs measurable_const

private theorem discard_bound (A x : ℝ) :
    discarded A x ≤ exp (-A)*(exp (2*x)+exp (-2*x)) := by
  unfold discarded
  split
  next h =>
    have h₁ : |x| ≤ exp (-A)*exp (2*|x|) := by
      rw [← exp_add]
      linarith only [h,add_one_le_exp (-A+2*|x|)]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hx,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  next => positivity

theorem score_bound {A p : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p) (x : ℝ) :
    |p*x| ≤ A*p + p*discarded A x := by
  rw [abs_mul,abs_of_nonneg hp,mul_comm A p,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hp
  unfold discarded
  split
  · exact le_add_of_nonneg_left hA
  · rw [add_zero]
    exact le_of_not_gt (by assumption)

/-- Polynomial score truncation. For the manuscript take L = K times
the logarithmic scale. The bound concerns the expectation of the full
discarded absolute score, not just the probability of the event. -/
theorem Increments.truncate (q : Increments μ n ℱ X V)
    (hv : ∀ᵐ ω ∂μ, variance V n ω ≤ (B:ℝ)) {A L : ℝ}
    (hA : 2*(B:ℝ)+L+1 ≤ A) :
    Integrable (fun ω => discarded A (total X n ω)) μ ∧
      (∫ ω, discarded A (total X n ω) ∂μ) ≤ exp (-L) := by
  obtain ⟨hp,hp'⟩ := q.moments hv 2
  obtain ⟨hm,hm'⟩ := q.moments hv (-2)
  let F (ω : Ω) := exp (-A)*(exp (2*total X n ω)+exp (-2*total X n ω))
  have hf : Integrable F μ := (hp.add hm).const_mul _
  have hi : Integrable (fun ω => discarded A (total X n ω)) μ := by
    have hs := (q.measurable_total le_rfl).mono (ℱ.le n) le_rfl
    refine hf.mono' ((discarded_measurable A).comp hs).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (discarded_nonneg _ _)]
    exact discard_bound _ _
  refine ⟨hi,(integral_mono hi hf (fun _ => discard_bound _ _)).trans ?_⟩
  unfold F
  rw [integral_const_mul,integral_add hp hm]
  refine (mul_le_mul_of_nonneg_left (add_le_add hp' hm') (exp_pos _).le).trans ?_
  rw [show (B:ℝ)*2^2/2 = 2*B by ring, show (B:ℝ)*(-2)^2/2 = 2*B by ring,
    ← two_mul, mul_left_comm,← exp_add]
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [hA])

omit [IsProbabilityMeasure μ] in
private theorem weighted {ρ : Measure Ω} {p g : Ω → ℝ}
    (hm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hl : μ = ρ.withDensity (fun x => ENNReal.ofReal (p x))) (hg : Integrable g μ) :
    Integrable (fun x => p x * g x) ρ ∧
      (∫ x, p x * g x ∂ρ) = ∫ x, g x ∂μ := by
  rw [hl] at hg ⊢
  have h := hm.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' h (.of_forall fun _ =>
    ENNReal.ofReal_lt_top)] at hg
  rw [integral_withDensity_eq_integral_toReal_smul h (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] at hg ⊢
  exact ⟨hg,trivial⟩

/-- The conditional Gaussian variance budget on the actual joint law
provides the error required by (realave). P is its density with respect
to the unshifted history law times Lebesgue measure. -/
theorem realave {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ} [SFinite ρ]
    {ν : Measure (Ξ × ℝ)} [IsProbabilityMeasure ν]
    {ℋ : Filtration ℕ (inferInstance : MeasurableSpace (Ξ × ℝ))}
    {Y : ℕ → Ξ × ℝ → ℝ} {U : ℕ → Ξ × ℝ → ℝ≥0}
    {P F : Ξ → ℝ → ℝ} {A L M h : ℝ} (q : Increments ν n ℋ Y U)
    (hv : ∀ᵐ x ∂ν, variance U n x ≤ (B:ℝ))
    (hm : Measurable (Function.uncurry P)) (hp : ∀ ω t, 0 ≤ P ω t)
    (hl : ν = (ρ.prod volume).withDensity (fun x => ENNReal.ofReal (P x.1 x.2)))
    (primitive : ∀ᵐ ω ∂ρ, ∀ a b, a ≤ b →
      P ω b - P ω a = ∫ t in Set.Ioc a b, P ω t * total Y n (ω,t))
    (hA : 2*(B:ℝ)+L+1 ≤ A) (h₀ : 0 ≤ A) (hh : 0 < h) (ha : h*A ≤ 1) (hM : 0 ≤ M)
    (hF : Measurable (Function.uncurry F)) (hb : ∀ ω t, F ω t ∈ Set.Icc 0 M) :
    (∫ ω, ∫ t, P ω t * F ω t ∂volume ∂ρ) ≤
      2/h * (∫ ω, ∫ t, P ω t * RealAverage.forward h (F ω) t ∂volume ∂ρ) + h*M*exp (-L) := by
  let D (ω : Ξ) (t : ℝ) := P ω t * total Y n (ω,t)
  let E (ω : Ξ) (t : ℝ) := P ω t * discarded A (total Y n (ω,t))
  have h₁ (x : Ξ × ℝ) : 0 ≤ Function.uncurry P x := hp x.1 x.2
  have hi : Integrable (Function.uncurry P) (ρ.prod volume) := by
    simpa only [mul_one] using (weighted hm h₁ hl (integrable_const (1:ℝ))).1
  obtain ⟨hc,ht⟩ := q.truncate hv hA
  obtain ⟨he,hg⟩ := weighted hm h₁ hl hc
  have hi' : Integrable (Function.uncurry E) (ρ.prod volume) := he
  have he' : (∫ ω, ∫ t, E ω t ∂volume ∂ρ) ≤ exp (-L) :=
    (integral_prod _ hi').symm.trans_le (hg.trans_le ht)
  refine RealAverage.realave (D := D) hh ha hM ?_ hi hi' he' hF hb
  filter_upwards [primitive,hi.prod_right_ae,hi'.prod_right_ae] with ω hw hip hie
  have mp : Measurable (P ω) := hm.comp ((measurable_const (a := ω)).prodMk measurable_id)
  have ms : Measurable (fun t : ℝ => total Y n (ω,t)) :=
    ((q.measurable_total le_rfl).mono (ℋ.le n) le_rfl).comp
      ((measurable_const (a := ω)).prodMk measurable_id)
  have me : Measurable (E ω) := mp.mul ((discarded_measurable A).comp ms)
  have hd (t) : |D ω t| ≤ A*P ω t + E ω t := score_bound h₀ (hp ω t) _
  refine ⟨mp,me,hp ω,fun t => mul_nonneg (hp ω t) (discarded_nonneg _ _),
    hip,hie,?_,hw,h₀,.of_forall hd⟩
  refine ((hip.const_mul A).add hie).mono' (mp.mul ms).aestronglyMeasurable
    (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact hd t
end Critical.Predictable
