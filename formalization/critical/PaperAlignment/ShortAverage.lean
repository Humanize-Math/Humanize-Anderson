import Critical.ShortTest

/-! Section 13, comparison of the two unmodified quadratic forms.
The physical law is the pushforward by the actual entry, so the test
vector is only required to belong to L². -/
noncomputable section
namespace Critical.ShortTest
open PAM4D FixedMass MeasureTheory Filter Topology Finset
open scoped InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {V : Type*} [MeasurableSpace V]

def EntryError (ν : ProbabilityMeasure V) (w : ℝ) (u : UnitTorusL2)
    (A R : V → UnitTorusOperator) (f : ℝ → ℝ) : ℝ :=
  |(∫ z, f ((⟪u,A z u⟫_ℂ).re/w^2) ∂(ν : Measure V)) -
    (∫ z, f ((⟪u,R z u⟫_ℂ).re/w^2) ∂(ν : Measure V))|

/- The averaging argument from Critical.ShortTest, specialized to no shift,
no modification, and the two directly evaluated entries. -/
namespace Unshifted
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
    (ha' : ∀ z, N.map (fun ω => a ω z) = N.map (fun ω => a ω z₀))
    (hb' : ∀ z, N.map (fun ω => b ω z) = N.map (fun ω => b ω z₀))
    {g : ℝ → ℂ} (hg : Continuous g) (gb : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun ω => ∫ z, g (a ω z) - g (b ω z) ∂P) N ∧
    (∫ ω, ∫ z, g (a ω z) - g (b ω z) ∂P ∂N) =
      (∫ ω, g (a ω z₀) ∂N) - ∫ ω, g (b ω z₀) ∂N := by
  let F (ω : V) (z : U) := g (a ω z) - g (b ω z)
  have hprod : Integrable (Function.uncurry F) (N.prod P) :=
    (bounded hg gb ha).sub (bounded hg gb hb)
  have hmA (z : U) : Measurable (fun ω => a ω z) :=
    ha.comp (measurable_id.prodMk (measurable_const (a := z)))
  have hmB (z : U) : Measurable (fun ω => b ω z) :=
    hb.comp (measurable_id.prodMk (measurable_const (a := z)))
  have eq (z : U) : (∫ ω, F ω z ∂N) = (∫ ω, g (a ω z₀) ∂N) -
      ∫ ω, g (b ω z₀) ∂N := by
    unfold F
    rw [integral_sub (bounded hg gb (hmA z)) (bounded hg gb (hmB z)),
      ← integral_map (hmA z).aemeasurable hg.aestronglyMeasurable,
      ← integral_map (hmB z).aemeasurable hg.aestronglyMeasurable,
      ha' z, hb' z, integral_map (hmA z₀).aemeasurable hg.aestronglyMeasurable,
      integral_map (hmB z₀).aemeasurable hg.aestronglyMeasurable]
  refine ⟨hprod.integral_prod_left, (integral_integral_swap (f := F) hprod).trans ?_⟩
  simp only [eq,integral_const,measureReal_univ_eq_one,one_smul]

private theorem average {U : Type*} [MeasurableSpace U] (P : Measure U)
    [IsProbabilityMeasure P] (N : Measure V) [IsProbabilityMeasure N]
    (a b : V → U → ℝ) (z₀ : U)
    (ha : Measurable (Function.uncurry a)) (hm : Measurable (Function.uncurry b))
    (ha' : ∀ z, N.map (fun ω => a ω z) = N.map (fun ω => a ω z₀))
    (hb' : ∀ z, N.map (fun ω => b ω z) = N.map (fun ω => b ω z₀))
    {bad : Set V} (hbad : MeasurableSet bad)
    {cost : V → ℝ} (hc : Integrable cost N) (hn : ∀ ω, 0 ≤ cost ω)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (good : ∀ ω ∉ bad, ∀ F : U → ℂ, Integrable F P →
        (∀ z, F z = f (a ω z) - f (b ω z)) → ‖∫ z, F z ∂P‖ ≤ cost ω) :
    ‖(∫ ω, f (a ω z₀) ∂N) - ∫ ω, f (b ω z₀) ∂N‖ ≤
      (∫ ω, cost ω ∂N) + N.real bad * 2 := by
  let F (ω : V) (z : U) := f (a ω z) - f (b ω z)
  have hi (ω : V) : Integrable (F ω) P := by
    have h₁ : Measurable (a ω) :=
      ha.comp ((measurable_const (a := ω)).prodMk measurable_id)
    have h₂ : Measurable (b ω) :=
      hm.comp ((measurable_const (a := ω)).prodMk measurable_id)
    exact (bounded hf hb h₁).sub (bounded hf hb h₂)
  obtain ⟨hint,he⟩ := stationary P N a b z₀ ha hm ha' hb' hf hb
  rw [← he]
  refine split hbad hint hc hn (fun ω hω => good ω hω (F ω) (hi ω) (fun _ => rfl)) ?_
  intro ω
  exact norm_integral_le_of_norm_le_const (f := F ω) (μ := P)
    (.of_forall fun z => two hb (a ω z) (b ω z)) |>.trans_eq (by simp)

end Unshifted

theorem translated_short (ν : ProbabilityMeasure V) (p : Translates)
    (A R : V → UnitTorusOperator)
    (ha : Measurable (fun x : V × UnitTorus => p.eval (A x.1) x.2))
    (hr : Measurable (fun x : V × UnitTorus => p.eval (R x.1) x.2))
    (hA : ∀ z, (ν : Measure V).map (fun ω => p.eval (A ω) z) =
      (ν : Measure V).map (fun ω => p.eval (A ω) 0))
    (hR : ∀ z, (ν : Measure V).map (fun ω => p.eval (R ω) z) =
      (ν : Measure V).map (fun ω => p.eval (R ω) 0))
    {E : Set V} (hE : MeasurableSet E) {D : V → ℝ}
    (hD : ∀ ω, 0 ≤ D ω) (hi : Integrable D (ν : Measure V))
    {δ : ℝ} (hd : 0 ≤ δ) (ho : ∀ ω ∉ E, NuclearTail (A ω - R ω) (D ω) δ)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) (hl : ∀ x y, |f x-f y| ≤ |x-y|) :
    EntryError ν p.w (p.f 0) A R f ≤
      1/p.w^2 * (δ*p.C + (∫ ω, D ω ∂(ν : Measure V))*(p.B*p.w^4)) +
        (ν : Measure V).real E * 2 := by
  have hc : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hl x y
  let g := fun x => (f x : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hc
  have hb : ∀ x, ‖g x‖ ≤ 1 := fun x => by simpa [g] using hf x
  have hg' (x y) : ‖g x-g y‖ ≤ 1*|x-y| := by
    rw [show g x-g y = ((f x-f y:ℝ):ℂ) by simp [g],Complex.norm_real,Real.norm_eq_abs,one_mul]
    exact hl x y
  let K := p.B*p.w^4
  have hc' : Integrable (fun ω => 1/p.w^2 * (δ*p.C + D ω*K)) (ν : Measure V) :=
    ((integrable_const (δ*p.C)).add (hi.mul_const K)).const_mul (1/p.w^2)
  have hs := Unshifted.average (p.P : Measure UnitTorus) (ν : Measure V)
    (fun ω => p.eval (A ω)) (fun ω => p.eval (R ω)) 0 ha hr hA hR hE hc'
    (fun ω => mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg hd p.nonneg) (mul_nonneg (hD ω) (mul_nonneg p.Bpos (by positivity)))))
    hg hb (by
      intro ω hω F hi' he
      refine NuclearTail.average (p := p) (A := A ω) (R := R ω)
        (ho ω hω) hi' zero_le_one (fun z => ?_)
      rw [he z]
      exact hg' _ _)
  unfold g at hs
  rw [integral_complex_ofReal,integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,integral_const_mul,integral_add (integrable_const _) (hi.mul_const K),
    integral_const,measureReal_univ_eq_one,one_smul,integral_mul_const] at hs
  exact hs

end Critical.ShortTest
