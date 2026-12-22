import Critical.MomentTest
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Localized quadratic tests on the real inverse, §13

An operator comparison is supplied off the clipping and pole event.
Finite singular value sums control the trace class part and a separate
operator norm controls the spectral tail. The translation laws are used
only at the two endpoints. The final modification of the gapped variable
has its own exceptional event.
-/
noncomputable section
namespace Critical.ShortTest
open PAM4D FixedMass MeasureTheory Filter Topology Finset
open scoped InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Quadratic tests translated on the unit torus. The frame inequality is
the single-vector Parseval bound with sup |f̂_w|² ≤ B w⁴. -/
structure Translates where
  P : ProbabilityMeasure UnitTorus
  f : UnitTorus → UnitTorusL2
  w : ℝ
  wpos : 0 < w
  C : ℝ
  nonneg : 0 ≤ C
  B : ℝ
  Bpos : 0 ≤ B
  size : ∀ z, ‖f z‖^2 ≤ C
  frame : ∀ u : UnitTorusL2, ‖u‖ = 1 →
    Integrable (fun z => ‖⟪f z,u⟫_ℂ‖^2) (P : Measure UnitTorus) ∧
    (∫ z, ‖⟪f z,u⟫_ℂ‖^2 ∂(P : Measure UnitTorus)) ≤ B*w^4

def Translates.eval (p : Translates) (R : UnitTorusOperator) (z : UnitTorus) : ℝ :=
  (⟪p.f z, R (p.f z)⟫_ℂ).re / p.w^2

def rank (u v : UnitTorusL2) : UnitTorusOperator := (innerSL ℂ v).smulRight u

/-- An operator norm tail of size δ, plus a nuclear term of cost D.
Each finite approximation may be chosen separately on each sample. -/
def NuclearTail (J : UnitTorusOperator) (D δ : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (u v : ℕ → UnitTorusL2) (a : ℕ → ℝ),
    (∀ i ∈ range n, ‖u i‖ = 1 ∧ ‖v i‖ = 1 ∧ 0 ≤ a i) ∧
    (∑ i ∈ range n, a i) ≤ D ∧
    ‖J - ∑ i ∈ range n, a i • rank (u i) (v i)‖ ≤ δ + ε

private def pair (p : Translates) (u v : UnitTorusL2) (z : UnitTorus) : ℝ :=
  (‖⟪p.f z,u⟫_ℂ‖^2 + ‖⟪p.f z,v⟫_ℂ‖^2)/2

private theorem pair_bound (p : Translates) {u v : UnitTorusL2}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Integrable (pair p u v) (p.P : Measure UnitTorus) ∧
    (∫ z, pair p u v z ∂(p.P : Measure UnitTorus)) ≤ p.B*p.w^4 := by
  obtain ⟨hi,h₁⟩ := p.frame u hu
  obtain ⟨hj,h₂⟩ := p.frame v hv
  refine ⟨(hi.add hj).div_const _,?_⟩
  unfold pair
  rw [integral_div,integral_add hi hj]
  linarith

private theorem one_entry (p : Translates) (u v : UnitTorusL2)
    {a : ℝ} (ha : 0 ≤ a) (z : UnitTorus) :
    ‖⟪p.f z, (a • rank u v) (p.f z)⟫_ℂ‖ ≤ a * pair p u v z := by
  rw [ContinuousLinearMap.smul_apply, inner_smul_right_eq_smul, norm_smul,
    Real.norm_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  change ‖⟪p.f z, ⟪v,p.f z⟫_ℂ • u⟫_ℂ‖ ≤ _
  rw [inner_smul_right, norm_mul, norm_inner_symm]
  unfold pair
  nlinarith [sq_nonneg (‖⟪p.f z,u⟫_ℂ‖ - ‖⟪p.f z,v⟫_ℂ‖)]

private theorem entry_sum (p : Translates) (J : UnitTorusOperator) (z : UnitTorus)
    (n : ℕ) (u v : ℕ → UnitTorusL2) (a : ℕ → ℝ) {δ : ℝ}
    (ha : ∀ i ∈ range n, 0 ≤ a i)
    (hJ : ‖J - ∑ i ∈ range n, a i • rank (u i) (v i)‖ ≤ δ) :
    ‖⟪p.f z, J (p.f z)⟫_ℂ‖ ≤ δ*p.C +
      ∑ i ∈ range n, a i * pair p (u i) (v i) z := by
  let R := ∑ i ∈ range n, a i • rank (u i) (v i)
  have h : ‖⟪p.f z, (J-R) (p.f z)⟫_ℂ‖ ≤ δ*p.C := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((J-R).le_opNorm _) (norm_nonneg _)).trans ?_
    rw [← mul_assoc, mul_comm ‖p.f z‖, mul_assoc, ← sq]
    exact mul_le_mul hJ (p.size z) (sq_nonneg _) ((norm_nonneg _).trans hJ)
  have hsum : ‖⟪p.f z,R (p.f z)⟫_ℂ‖ ≤ ∑ i ∈ range n, a i * pair p (u i) (v i) z := by
    rw [show R = _ from rfl, ContinuousLinearMap.sum_apply, inner_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => one_entry p _ _ (ha i hi) z)
  rw [ContinuousLinearMap.sub_apply,inner_sub_right] at h
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add h hsum)

/-- Averaging translated entries gains w⁴ on the nuclear term before
the w⁻² rescaling of the observable. -/
theorem NuclearTail.average {p : Translates} {A R : UnitTorusOperator} {D δ : ℝ}
    (h : NuclearTail (A-R) D δ) {F : UnitTorus → ℂ}
    (hi : Integrable F (p.P : Measure UnitTorus)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ z, ‖F z‖ ≤ L*|p.eval A z - p.eval R z|) :
    ‖∫ z, F z ∂(p.P : Measure UnitTorus)‖ ≤
      L/p.w^2 * (δ*p.C + D*(p.B*p.w^4)) := by
  have ht : Tendsto (fun ε : ℝ => L/p.w^2 * ((δ+ε)*p.C + D*(p.B*p.w^4)))
      (𝓝[>] 0) (𝓝 (L/p.w^2 * (δ*p.C + D*(p.B*p.w^4)))) := by
    simpa using (show Continuous (fun ε : ℝ =>
      L/p.w^2 * ((δ+ε)*p.C + D*(p.B*p.w^4))) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n,u,v,a,ha,hs,hJ⟩ := h ε hε
  let G (i : ℕ) (z : UnitTorus) := a i * pair p (u i) (v i) z
  have hg (i : ℕ) (hi : i ∈ range n) : Integrable (G i) (p.P : Measure UnitTorus) :=
    (pair_bound p (ha i hi).1 (ha i hi).2.1).1.const_mul _
  have hs' : (∫ z, ∑ i ∈ range n, G i z ∂(p.P : Measure UnitTorus)) ≤ D*(p.B*p.w^4) := by
    rw [integral_finset_sum _ hg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (mul_nonneg p.Bpos (by positivity)))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    unfold G
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (pair_bound p (ha i hi).1 (ha i hi).2.1).2 (ha i hi).2.2
  have hpow := p.wpos
  have h₀ : 0 ≤ L/p.w^2 := by positivity
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm
    (((integrable_const ((δ+ε)*p.C)).add (integrable_finset_sum _ hg)).const_mul (L/p.w^2))
    (fun z => (hf z).trans ?_)).trans ?_)
  · rw [Translates.eval,Translates.eval,← sub_div,abs_div,abs_of_nonneg (sq_nonneg p.w),
      ← Complex.sub_re, ← inner_sub_right, ← ContinuousLinearMap.sub_apply,
      ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      (entry_sum p _ z n u v a (fun i hi => (ha i hi).2.2) hJ)) h₀
  · rw [integral_const_mul, integral_add' (integrable_const _) (integrable_finset_sum _ hg),
      integral_const,show (p.P : Measure UnitTorus).real Set.univ = 1 by simp,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hs') h₀

variable {V : Type*} [MeasurableSpace V]
  {ν : ProbabilityMeasure V} {Y : V → ℝ} {μ : ProbabilityMeasure ℝ} {shift r c : ℝ}

/-- The two endpoint laws are stationary separately. The gapped entry at
the origin is changed only on the second exceptional set. -/
structure Comparison (ν : ProbabilityMeasure V) (Y : V → ℝ)
    (μ : ProbabilityMeasure ℝ) (shift r c : ℝ) where
  p : Translates
  A : V → UnitTorusOperator
  R : V → UnitTorusOperator
  left_meas : Measurable (fun x : V × UnitTorus => p.eval (A x.1) x.2)
  right_meas : Measurable (fun x : V × UnitTorus => p.eval (R x.1) x.2)
  left_law : ∀ z, (ν : Measure V).map (fun ω => p.eval (A ω) z) = (μ : Measure ℝ)
  right_law : ∀ z, (ν : Measure V).map (fun ω => p.eval (R ω) z) =
    (ν : Measure V).map (fun ω => p.eval (R ω) 0)
  poles : Set V
  poles_meas : MeasurableSet poles
  D : V → ℝ
  nonneg : ∀ ω, 0 ≤ D ω
  cost : Integrable D (ν : Measure V)
  δ : ℝ
  tail : 0 ≤ δ
  operators : ∀ ω ∉ poles, NuclearTail (A ω - R ω) (D ω) δ
  changed : Set V
  changed_meas : MeasurableSet changed
  unchanged : ∀ ω ∉ changed, p.eval (R ω) 0 - shift = Y ω
  budget : 4*|r|^3 / p.w^2 *
      (δ*p.C + (∫ ω, D ω ∂(ν : Measure V))*(p.B*p.w^4)) +
      (ν : Measure V).real poles * 2 + (ν : Measure V).real changed * 2 ≤ c/12*r^11

private theorem split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {bad : Set Ω} {F : Ω → ℂ} {cost : Ω → ℝ}
    (hm : MeasurableSet bad) (hi : Integrable F P) (hc : Integrable cost P)
    (hn : ∀ ω, 0 ≤ cost ω)
    (hg : ∀ ω ∉ bad, ‖F ω‖ ≤ cost ω) (hb : ∀ ω, ‖F ω‖ ≤ 2) :
    ‖∫ ω, F ω ∂P‖ ≤ (∫ ω, cost ω ∂P) + P.real bad * 2 := by
  have hind := (integrable_const (2 : ℝ) (μ := P)).indicator hm
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (hc.add hind) ?_).trans_eq ?_)
  · intro ω
    rw [Pi.add_apply]
    by_cases h : ω ∈ bad
    · rw [Set.indicator_of_mem h]
      exact (hb ω).trans (le_add_of_nonneg_left (hn ω))
    · rw [Set.indicator_of_not_mem h,add_zero]
      exact hg ω h
  · rw [integral_add' hc hind, integral_indicator_const _ hm, smul_eq_mul]

private theorem bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {X : Ω → ℝ} (hm : Measurable X) :
    Integrable (fun ω => f (X ω)) P :=
  (integrable_const (1:ℝ)).mono' (hf.measurable.comp hm).aestronglyMeasurable
    (.of_forall fun _ => hb _)

private theorem two {f : ℝ → ℂ} (hb : ∀ x, ‖f x‖ ≤ 1) (x y : ℝ) :
    ‖f x-f y‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (by norm_num))

private theorem stationary {U : Type*} [MeasurableSpace U] (P : Measure U)
    [IsProbabilityMeasure P] (N : Measure V) [IsProbabilityMeasure N]
    (a b : V → U → ℝ) (z₀ : U)
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (ha' : ∀ z, N.map (fun ω => a ω z) = (μ : Measure ℝ))
    (hb' : ∀ z, N.map (fun ω => b ω z) = N.map (fun ω => b ω z₀))
    {g : ℝ → ℂ} (hg : Continuous g) (gb : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun ω => ∫ z, g (a ω z) - g (b ω z) ∂P) N ∧
    (∫ ω, ∫ z, g (a ω z) - g (b ω z) ∂P ∂N) =
      (∫ x, g x ∂(μ : Measure ℝ)) - ∫ ω, g (b ω z₀) ∂N := by
  let F (ω : V) (z : U) := g (a ω z) - g (b ω z)
  have hprod : Integrable (Function.uncurry F) (N.prod P) :=
    (bounded hg gb ha).sub (bounded hg gb hb)
  have hmA (z : U) : Measurable (fun ω => a ω z) :=
    ha.comp (measurable_id.prodMk (measurable_const (a := z)))
  have hmB (z : U) : Measurable (fun ω => b ω z) :=
    hb.comp (measurable_id.prodMk (measurable_const (a := z)))
  have eq (z : U) : (∫ ω, F ω z ∂N) = (∫ x, g x ∂(μ : Measure ℝ)) -
      ∫ ω, g (b ω z₀) ∂N := by
    unfold F
    rw [integral_sub (bounded hg gb (hmA z)) (bounded hg gb (hmB z)),
      ← integral_map (hmA z).aemeasurable hg.aestronglyMeasurable,
      ← integral_map (hmB z).aemeasurable hg.aestronglyMeasurable,
      ha' z, hb' z, integral_map (hmB z₀).aemeasurable hg.aestronglyMeasurable]
  refine ⟨hprod.integral_prod_left, (integral_integral_swap (f := F) hprod).trans ?_⟩
  simp only [eq,integral_const,measureReal_univ_eq_one,one_smul]

private theorem modification {b : V → ℝ} (hm : Measurable b)
    (hY : Measurable Y) {bad : Set V} (hbad : MeasurableSet bad)
    (he : ∀ ω ∉ bad, b ω - shift = Y ω)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∫ ω, f (b ω - shift) ∂(ν : Measure V)) - ∫ ω, f (Y ω) ∂(ν : Measure V)‖ ≤
      (ν : Measure V).real bad * 2 := by
  have hi : Integrable (fun ω => f (b ω - shift)) (ν : Measure V) :=
    bounded hf hb (hm.sub measurable_const)
  rw [← integral_sub hi (bounded hf hb hY)]
  refine (split hbad (hi.sub (bounded hf hb hY)) (integrable_const 0)
    (fun _ => le_rfl) ?_ (fun _ => two hb _ _)).trans_eq (by simp)
  intro ω hω
  simp only [Pi.sub_apply,he ω hω,sub_self,norm_zero,le_refl]

private theorem compare_integrals {U : Type*} [MeasurableSpace U] (P : Measure U)
    [IsProbabilityMeasure P] (a b : V → U → ℝ) (z₀ : U)
    (ha : Measurable (Function.uncurry a)) (hm : Measurable (Function.uncurry b))
    (ha' : ∀ z, (ν : Measure V).map (fun ω => a ω z) = (μ : Measure ℝ))
    (hb' : ∀ z, (ν : Measure V).map (fun ω => b ω z) =
      (ν : Measure V).map (fun ω => b ω z₀))
    (hY : Measurable Y) {bad changed : Set V}
    (hbad : MeasurableSet bad) (hch : MeasurableSet changed)
    (heq : ∀ ω ∉ changed, b ω z₀ - shift = Y ω)
    {cost : V → ℝ} (hc : Integrable cost (ν : Measure V)) (hn : ∀ ω, 0 ≤ cost ω)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (good : ∀ ω ∉ bad, ∀ F : U → ℂ, Integrable F P →
        (∀ z, F z = f (a ω z-shift) - f (b ω z-shift)) → ‖∫ z, F z ∂P‖ ≤ cost ω) :
    ‖(∫ x, f (x-shift) ∂(μ : Measure ℝ)) - ∫ ω, f (Y ω) ∂(ν : Measure V)‖ ≤
      (∫ ω, cost ω ∂(ν : Measure V)) +
        (ν : Measure V).real bad * 2 + (ν : Measure V).real changed * 2 := by
  let g (x : ℝ) := f (x-shift)
  have hg : Continuous g := hf.comp (continuous_id.sub continuous_const)
  have gb (x) : ‖g x‖ ≤ 1 := hb _
  let F (ω : V) (z : U) := g (a ω z) - g (b ω z)
  have hmB : Measurable (fun ω => b ω z₀) :=
    hm.comp (measurable_id.prodMk (measurable_const (a := z₀)))
  have hi (ω : V) : Integrable (F ω) P := by
    have h₁ : Measurable (a ω) :=
      ha.comp ((measurable_const (a := ω)).prodMk measurable_id)
    have h₂ : Measurable (b ω) :=
      hm.comp ((measurable_const (a := ω)).prodMk measurable_id)
    exact (bounded hg gb h₁).sub (bounded hg gb h₂)
  obtain ⟨hint, he⟩ := stationary (μ := μ) P (ν : Measure V)
    a b z₀ ha hm ha' hb' hg gb
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∫ ω, g (b ω z₀) ∂(ν : Measure V)) _).trans (add_le_add ?_ ?_)
  · change ‖(∫ x, g x ∂(μ : Measure ℝ)) - ∫ ω, g (b ω z₀) ∂(ν : Measure V)‖ ≤ _
    rw [← he]
    refine split hbad hint hc hn (fun ω hω => good ω hω _ (hi ω) (fun _ => rfl)) ?_
    intro ω
    simpa using norm_integral_le_of_norm_le_const
      (f := F ω) (μ := P) (.of_forall fun z => two gb (a ω z) (b ω z))
  · exact modification (ν := ν) (shift := shift) hmB hY hch heq hf hb

/-- The short-test lemma for bounded Lipschitz observables, including
the two exceptional probabilities. No integrability of A is used. -/
theorem Comparison.short (q : Comparison ν Y μ shift r c) (hY : Measurable Y)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, ‖f x-f y‖ ≤ L*|x-y|) :
    ‖(∫ x, f (x-shift) ∂(μ : Measure ℝ)) - ∫ ω, f (Y ω) ∂(ν : Measure V)‖ ≤
      L / q.p.w^2 *
        (q.δ*q.p.C + (∫ ω, q.D ω ∂(ν : Measure V))*(q.p.B*q.p.w^4)) +
        (ν : Measure V).real q.poles * 2 + (ν : Measure V).real q.changed * 2 := by
  let K := q.p.B*q.p.w^4
  have hc : Integrable (fun ω => L/q.p.w^2 * (q.δ*q.p.C + q.D ω*K)) (ν : Measure V) :=
    ((integrable_const (q.δ*q.p.C)).add (q.cost.mul_const K)).const_mul (L/q.p.w^2)
  refine (compare_integrals (μ := μ) (ν := ν) (shift := shift)
    (q.p.P : Measure UnitTorus) (fun ω => q.p.eval (q.A ω))
    (fun ω => q.p.eval (q.R ω)) 0 q.left_meas q.right_meas q.left_law q.right_law
    hY q.poles_meas q.changed_meas q.unchanged hc ?_ hf hb ?_).trans_eq ?_
  · intro ω
    exact mul_nonneg (div_nonneg hL (sq_nonneg _))
      (add_nonneg (mul_nonneg q.tail q.p.nonneg) (mul_nonneg (q.nonneg ω)
        (mul_nonneg q.p.Bpos (by positivity))))
  · intro ω hω F hi he
    refine NuclearTail.average (p := q.p) (A := q.A ω) (R := q.R ω)
      (q.operators ω hω) hi hL (fun z => ?_)
    rw [he z]
    simpa only [sub_sub_sub_cancel_right] using
      hl (q.p.eval (q.A ω) z-shift) (q.p.eval (q.R ω) z-shift)
  · rw [integral_const_mul, integral_add (integrable_const _) (q.cost.mul_const K),
      integral_const,measureReal_univ_eq_one,one_smul,integral_mul_const]

private def phase (s x : ℝ) : ℂ := Complex.exp (↑(s*x) * Complex.I)

private theorem phase_bound (s x : ℝ) : ‖phase s x‖ ≤ 1 :=
  (Complex.norm_exp_ofReal_mul_I _).le

private theorem phase_lip (s x y : ℝ) :
    ‖phase s x - phase s y‖ ≤ (2*|s|)*|x-y| := by
  have hd : ‖↑(s*x)*Complex.I - ↑(s*y)*Complex.I‖ = |s| * |x-y| := by
    rw [← sub_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,← mul_sub,abs_mul]
  rw [mul_assoc, ← hd]
  by_cases h : ‖↑(s*x)*Complex.I - ↑(s*y)*Complex.I‖ < 1
  · have hh := Complex.locally_lipschitz_exp (r := 1) zero_le_one le_rfl _ _ h
    rw [Complex.norm_exp_ofReal_mul_I, mul_one, one_add_one_eq_two] at hh
    exact hh
  · exact (two (phase_bound s) _ _).trans (le_mul_of_one_le_right (by norm_num) (le_of_not_gt h))

/-- In the centered comparison only the modified law needs moments. -/
theorem Comparison.compare (q : Comparison ν Y μ shift r c) (hY : Measurable Y)
    {modified : ProbabilityMeasure ℝ} (law : (ν : Measure V).map Y = (modified : Measure ℝ)) :
    ∀ s ∈ ({r^3, 2*r^3} : Set ℝ),
      ‖charFun ((μ : Measure ℝ).map (fun x => x-shift)) s -
        charFun (modified : Measure ℝ) s‖ ≤ c/12*r^11 := by
  intro s hs
  have hr : 2*|s| ≤ 4*|r|^3 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · rw [abs_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      ring_nf
      exact le_rfl
  have hp : Continuous (phase s) := by unfold phase; fun_prop
  have h := q.short hY hp (phase_bound s) (L := 4*|r|^3) (by positivity)
    (fun x y => (phase_lip s x y).trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _)))
  rw [← law, charFun_apply_real, charFun_apply_real,
    integral_map (Measurable.aemeasurable (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hY.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simpa only [phase,Complex.ofReal_mul] using h.trans q.budget

end Critical.ShortTest
