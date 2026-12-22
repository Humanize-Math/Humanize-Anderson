import FixedMass.GaussianContourBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Real translations with the insertion masks held fixed, §5

The auxiliary coordinates remain fixed. On each slice the density has an
absolutely continuous representative with integrable derivative. Average
its integral identity over the whole preceding interval. This gives the
factor two when the interval length times the score cutoff is at most one.
Only bounded measurability is needed for the nonnegative test.
-/
noncomputable section
namespace Critical.RealAverage
open MeasureTheory ProbabilityTheory Set Filter Function Finset
open scoped NNReal InnerProductSpace

/-- The j-th log factor is the Wiener pairing with the predictable
translation minus half its squared norm. -/
def density {n : ℕ} (v : ℝ≥0) (logFactor : Fin n → ℝ → ℝ) (t : ℝ) :=
  gaussianPDFReal 0 v t * Real.exp (∑ j, logFactor j t)

/-- At a point of differentiability of all the conditional log factors,
the score includes the density derivative of the original coordinate. -/
theorem score {n : ℕ} (v : ℝ≥0) {L : Fin n → ℝ → ℝ} {d : Fin n → ℝ} {t : ℝ}
    (hd : ∀ j, HasDerivAt (L j) (d j) t) :
    HasDerivAt (density v L) ((-t/(v:ℝ) + ∑ j, d j) * density v L t) t := by
  have hs := HasDerivAt.sum (A := L) (A' := d) (u := univ) (fun j _ => hd j)
  convert (FixedMass.hasDerivAt_centeredGaussianPDFReal v t).mul hs.exp using 1
  unfold density
  ring

/-- In the spatial version W j t denotes the scalar Wiener pairing of
the fixed auxiliary coordinate with m j t. The hypotheses are local
differentiability statements at t. They do not require a white noise
sample to be a bounded functional on L². -/
theorem translated_score {n : ℕ} (v : ℝ≥0) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : Fin n → ℝ → H} {m' : Fin n → H}
    {W : Fin n → ℝ → ℝ} {W' : Fin n → ℝ} {t : ℝ}
    (hm : ∀ j, HasDerivAt (m j) (m' j) t)
    (hW : ∀ j, HasDerivAt (W j) (W' j) t) :
    let p := density v (fun j u => W j u - ‖m j u‖^2/2)
    HasDerivAt p ((-t/(v:ℝ) + ∑ j, (W' j - ⟪m j t,m' j⟫_ℝ))*p t) t := by
  apply score v
  intro j
  convert (hW j).sub ((hm j).norm_sq.div_const 2) using 1
  ring

/-- Integral form of the weak derivative in (scoredensity). The error
is a density on the full real line and need not be independent of the test. -/
structure Density (p d e : ℝ → ℝ) (A : ℝ) : Prop where
  measurable : Measurable p
  measurable_error : Measurable e
  positive : ∀ t, 0 ≤ p t
  positive_error : ∀ t, 0 ≤ e t
  integrable : Integrable p
  integrable_error : Integrable e
  derivative : Integrable d
  primitive : ∀ a b, a ≤ b → p b - p a = ∫ s in Ioc a b, d s
  cutoff : 0 ≤ A
  estimate : ∀ᵐ t : ℝ, |d t| ≤ A*p t + e t

def forward (h : ℝ) (J : ℝ → ℝ) (t : ℝ) := ∫ u in Ioc 0 h, J (t+u)
def backward (h : ℝ) (p : ℝ → ℝ) (t : ℝ) := ∫ u in Ioc 0 h, p (t-u)

variable {p d e J : ℝ → ℝ} {A M h : ℝ}

theorem backward_eq (hh : 0 < h) (p : ℝ → ℝ) (t : ℝ) :
    backward h p t = ∫ u in Ioc (t-h) t, p u := by
  rw [backward,← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_comp_sub_left,sub_zero,
    intervalIntegral.integral_of_le (sub_le_self t hh.le)]

/-- The density at t is bounded by an average on [t-h,t]. The variation
term uses the same p-average, so no regularity of J is needed. -/
theorem Density.pointwise (q : Density p d e A) (hh : 0 < h) (ha : h*A ≤ 1) (t : ℝ) :
    p t ≤ 2/h * backward h p t + backward h e t := by
  let I := Ioc (t-h) t
  let g (s : ℝ) := A*p s + e s
  have hi : Integrable g := (q.integrable.const_mul _).add q.integrable_error
  have hn : ∀ s, 0 ≤ g s := fun s =>
    add_nonneg (mul_nonneg q.cutoff (q.positive s)) (q.positive_error s)
  have hp (s : ℝ) (hs : s ∈ I) : p t ≤ p s + ∫ r in I, g r := by
    rw [add_comm,← sub_le_iff_le_add,q.primitive s t hs.2]
    refine (setIntegral_mono_ae q.derivative.integrableOn hi.integrableOn
      (q.estimate.mono fun _ hr => le_of_abs_le hr)).trans ?_
    exact setIntegral_mono_set hi.integrableOn (.of_forall hn)
      (.of_forall fun _ h => ⟨hs.1.trans h.1,h.2⟩)
  have ht := setIntegral_mono_on (s := I) (integrable_const (p t))
    (q.integrable.integrableOn.add (integrable_const (∫ r in I, g r))) measurableSet_Ioc hp
  have hv : (volume : Measure ℝ).real I = h := by
    rw [Real.volume_real_Ioc_of_le (sub_le_self _ hh.le)]
    ring
  have he : (∫ s in I, g s) = A*(∫ s in I, p s) + ∫ s in I, e s := by
    unfold g
    rw [integral_add (q.integrable.integrableOn.const_mul _) q.integrable_error.integrableOn,
      integral_const_mul]
  rw [setIntegral_const,integral_add' q.integrable.integrableOn (integrable_const _),
    setIntegral_const,hv,smul_eq_mul,smul_eq_mul,he] at ht
  rw [backward_eq hh,backward_eq hh]
  apply le_of_mul_le_mul_left _ hh
  rw [mul_add,← mul_assoc h, mul_div_cancel₀ _ hh.ne']
  have hj : 0 ≤ ∫ s in I, p s := integral_nonneg q.positive
  linarith only [ht,mul_le_mul_of_nonneg_right ha hj]

private theorem shift_average (p : ℝ → ℝ) (hp : Integrable p) (hm : Measurable p)
    (h : ℝ) (hJ : Measurable J) (hb : ∀ t, |J t| ≤ M) :
    Integrable (fun t => backward h p t * J t) ∧
      (∫ t, backward h p t * J t) = ∫ t, p t * forward h J t := by
  let U := (volume : Measure ℝ).restrict (Ioc 0 h)
  letI : IsFiniteMeasure U := by unfold U; infer_instance
  let f (u t : ℝ) := p (t-u) * J t
  let g (u t : ℝ) := p t * J (t+u)
  have hp₁ : Integrable (fun z : ℝ × ℝ => p (z.2-z.1)) (U.prod volume) := by
    apply (integrable_prod_iff (hm.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun u => hp.comp_sub_right u,?_⟩
    change Integrable (fun u : ℝ => ∫ t : ℝ, ‖p (t-u)‖) U
    simp only [integral_sub_right_eq_self (‖p ·‖)]
    exact integrable_const _
  have hp₂ : Integrable (fun z : ℝ × ℝ => p z.2) (U.prod volume) := by
    apply (integrable_prod_iff (hm.comp measurable_snd).aestronglyMeasurable).mpr
    exact ⟨.of_forall fun _ => hp,integrable_const (∫ t, ‖p t‖)⟩
  have hf : Integrable (uncurry f) (U.prod volume) := by
    have hmf : Measurable (uncurry f) :=
      (hm.comp (measurable_snd.sub measurable_fst)).mul (hJ.comp measurable_snd)
    refine (hp₁.norm.mul_const M).mono' hmf.aestronglyMeasurable (.of_forall fun z => ?_)
    simp only [uncurry_apply_pair,uncurry,f,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  have hg : Integrable (uncurry g) (U.prod volume) := by
    have hmg : Measurable (uncurry g) :=
      (hm.comp measurable_snd).mul (hJ.comp (measurable_snd.add measurable_fst))
    refine (hp₂.norm.mul_const M).mono' hmg.aestronglyMeasurable (.of_forall fun z => ?_)
    simp only [uncurry,g,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  have he (u : ℝ) : (∫ t, f u t) = ∫ t, g u t := by
    rw [← integral_add_right_eq_self (f u) u]
    simp only [f,g,add_sub_cancel_right]
  constructor
  · simpa only [f,backward,U,uncurry,integral_mul_const] using hf.integral_prod_right
  · have hs := (integral_integral_swap (f := f) hf).symm.trans
      ((integral_congr_ae (.of_forall he)).trans (integral_integral_swap (f := g) hg))
    simpa only [f,g,backward,forward,U,integral_mul_const,integral_const_mul] using hs

theorem forward_bound (hh : 0 < h) (hJ : Measurable J)
    (hb : ∀ t, J t ∈ Icc 0 M) (t : ℝ) :
    forward h J t ∈ Icc 0 (h*M) := by
  have hi : IntegrableOn (fun u : ℝ => J (t+u)) (Ioc 0 h) :=
    (integrable_const M).mono' (hJ.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (.of_forall fun u => by rw [Real.norm_of_nonneg (hb _).1]; exact (hb _).2)
  refine ⟨integral_nonneg (fun _ => (hb _).1),?_⟩
  refine (integral_mono hi (integrable_const M) (fun _ => (hb _).2)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hh.le,sub_zero,smul_eq_mul]

/-- (realave) for a fixed choice of all the other variables. The error
is h times the bound on J times the L¹ cost of the excess score. -/
theorem Density.realave (q : Density p d e A) (hh : 0 < h) (ha : h*A ≤ 1)
    (hJ : Measurable J) (hb : ∀ t, J t ∈ Icc 0 M) :
    (∫ t, p t * J t) ≤ 2/h * (∫ t, p t * forward h J t) + h*M * ∫ t, e t := by
  have hb' (t) : |J t| ≤ M := by rw [abs_of_nonneg (hb t).1]; exact (hb t).2
  obtain ⟨hp,hp'⟩ := shift_average p q.integrable q.measurable h hJ hb'
  obtain ⟨he,he'⟩ := shift_average e q.integrable_error q.measurable_error h hJ hb'
  have hi : Integrable (fun t => p t * J t) := by
    refine (q.integrable.mul_const M).mono' (q.measurable.mul hJ).aestronglyMeasurable
      (.of_forall fun t => ?_)
    rw [norm_mul,Real.norm_of_nonneg (q.positive t),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb' _) (q.positive _)
  have hf : Measurable (forward h J) :=
    (show Measurable (uncurry (fun t u : ℝ => J (t+u))) from
      hJ.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'
      |>.measurable
  have hf' : Integrable (fun t => e t * forward h J t) := by
    refine (q.integrable_error.mul_const (h*M)).mono'
      (q.measurable_error.mul hf).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [norm_mul,Real.norm_of_nonneg (q.positive_error t),
      Real.norm_of_nonneg (forward_bound hh hJ hb t).1]
    exact mul_le_mul_of_nonneg_left (forward_bound hh hJ hb t).2 (q.positive_error _)
  refine (integral_mono hi ((hp.const_mul (2/h)).add he) ?_).trans ?_
  · intro t
    refine (mul_le_mul_of_nonneg_right (q.pointwise hh ha t) (hb t).1).trans_eq ?_
    rw [add_mul,mul_assoc]
    rfl
  · rw [integral_add' (hp.const_mul (2/h)) he,integral_const_mul,hp',he',
      ← integral_const_mul (h*M)]
    refine add_le_add le_rfl (integral_mono hf' (q.integrable_error.const_mul _) (fun t => ?_))
    rw [mul_comm (h*M)]
    exact mul_le_mul_of_nonneg_left (forward_bound hh hJ hb t).2 (q.positive_error _)

private theorem bounded_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable g)
    {b : ℝ} (hb : ∀ x, g x ∈ Icc 0 b) : Integrable (fun x => f x * g x) μ := by
  refine (hf.norm.mul_const b).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hb x).1]
  exact mul_le_mul_of_nonneg_left (hb x).2 (norm_nonneg _)

/-- Integrate all remaining coordinates, including the fixed auxiliary
history. Only the full integral of the exceptional density is charged. -/
theorem realave {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P D E F : Ω → ℝ → ℝ} {ε : ℝ}
    (hh : 0 < h) (ha : h*A ≤ 1) (hM : 0 ≤ M)
    (hq : ∀ᵐ ω ∂μ, Density (P ω) (D ω) (E ω) A)
    (hp : Integrable (uncurry P) (μ.prod volume))
    (he : Integrable (uncurry E) (μ.prod volume))
    (cost : (∫ ω, ∫ t, E ω t ∂volume ∂μ) ≤ ε)
    (hm : Measurable (uncurry F)) (hb : ∀ ω t, F ω t ∈ Icc 0 M) :
    (∫ ω, ∫ t, P ω t * F ω t ∂volume ∂μ) ≤
      2/h * (∫ ω, ∫ t, P ω t * forward h (F ω) t ∂volume ∂μ) + h*M*ε := by
  have hf (ω) : Measurable (F ω) :=
    hm.comp ((measurable_const (a := ω)).prodMk measurable_id)
  let g (x : Ω × ℝ) (u : ℝ) := F x.1 (x.2+u)
  have hg : Measurable (uncurry g) :=
    hm.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.add measurable_snd))
  have hm' : Measurable (fun x : Ω × ℝ => forward h (F x.1) x.2) :=
    hg.stronglyMeasurable.integral_prod_right' |>.measurable
  have hi := (bounded_mul hp hm (b := M) (fun x => hb x.1 x.2)).integral_prod_left
  have hi' := (bounded_mul hp hm' (b := h*M)
    (fun x => forward_bound hh (hf x.1) (hb x.1) x.2)).integral_prod_left
  have hi'' := he.integral_prod_left
  refine (integral_mono_ae hi ((hi'.const_mul (2/h)).add (hi''.const_mul (h*M))) ?_).trans ?_
  · filter_upwards [hq] with ω hω
    exact hω.realave hh ha (hf ω) (hb ω)
  · rw [integral_add' (hi'.const_mul (2/h)) (hi''.const_mul (h*M)),integral_const_mul,
      integral_const_mul (h*M)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cost (by positivity))

/-- A two-sided exponential moment controls the contribution of the
large logarithmic derivative. No conditioning on activation is needed. -/
def excess (s A : ℝ) (p S : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-s*A)/s * (p t * (Real.exp (s*S t) + Real.exp (-s*S t)))

theorem excess_bound {s A p x : ℝ} (hs : 0 < s) (hp : 0 ≤ p) :
    |x*p| ≤ A*p + Real.exp (-s*A)/s * (p * (Real.exp (s*x) + Real.exp (-s*x))) := by
  have h₁ : Real.exp (s*|x|) ≤ Real.exp (s*x) + Real.exp (-s*x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h₂ : s*(|x|-A) ≤ Real.exp (-s*A) * (Real.exp (s*x)+Real.exp (-s*x)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
    rw [← Real.exp_add,show -s*A+s*|x| = s*(|x|-A) by ring]
    linarith only [Real.add_one_le_exp (s*(|x|-A))]
  rw [abs_mul,abs_of_nonneg hp]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add,← mul_assoc s _ (p * _),mul_div_cancel₀ _ hs.ne']
  linarith only [mul_le_mul_of_nonneg_right h₂ hp]

/-- Construct (scoredensity) and its explicit L¹ budget from the two
signed exponential score moments. The primitive identity is the
absolutely continuous representative of the conditional density. -/
theorem from_score {S : ℝ → ℝ} {s B : ℝ} (hs : 0 < s) (ha : 0 ≤ A)
    (mp : Measurable p) (mS : Measurable S) (hp : ∀ t, 0 ≤ p t) (ip : Integrable p)
    (primitive : ∀ a b, a ≤ b → p b - p a = ∫ t in Ioc a b, S t*p t)
    (mgf : ∀ r ∈ ({s,-s} : Set ℝ), Integrable (fun t => p t * Real.exp (r*S t)) ∧
      (∫ t, p t * Real.exp (r*S t)) ≤ B) :
    Density p (fun t => S t*p t) (excess s A p S) A ∧
      (∫ t, excess s A p S t) ≤ Real.exp (-s*A)/s * (2*B) := by
  obtain ⟨hl,hl'⟩ := mgf s (by simp)
  obtain ⟨hr,hr'⟩ := mgf (-s) (by simp)
  have hi : Integrable (excess s A p S) := by
    unfold excess
    simpa only [mul_add,Pi.add_apply] using
      (hl.add hr).const_mul (Real.exp (-s*A)/s)
  constructor
  · refine ⟨mp, ?_,hp,?_,ip,hi,?_,primitive,ha,.of_forall fun t => excess_bound hs (hp t)⟩
    · unfold excess
      fun_prop
    · intro t
      unfold excess
      have := hp t
      positivity
    · refine ((ip.const_mul A).add hi).mono' (mS.mul mp).aestronglyMeasurable
        (.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]
      exact excess_bound hs (hp t)
  · unfold excess
    simp_rw [mul_add (p _)]
    rw [integral_const_mul,integral_add hl hr,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hl' hr') (by positivity)

end Critical.RealAverage
