import Critical.Main
import Critical.BLDistance
import Critical.ProbabilityComplete

/-!
The minimal comparison criterion of Corollary `mincrit`.
For a fixed dyadic scale the comparison laws range in a compact image.
No comparison of two trajectories is used.
-/
noncomputable section
namespace Critical.Subsequence
open Filter Topology MeasureTheory ProbabilityTheory Set
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

/-- At one scale the same comparison law provides both the shadow and D. -/
def AtScale (μ : ℕ → Law) (C c d : ℝ) (j : ℕ) : Prop :=
  ∃ (A : Set Law) (B : Set Test), IsCompact A ∧ IsCompact B ∧
    ∀ᶠ n in atTop, ∃ ν ∈ A, ∃ f ∈ B,
      RealAxis.BLBound (μ n : Measure Fourier) (ν : Measure Fourier)
        (C * Real.exp (-c * scale j)) ∧
      ‖f.val‖ ≤ Real.exp (c * scale j / 2) ∧
      witness (phase testLaw f ν) ((scale j ^ 3)⁻¹) ≤ -(d / (scale j ^ 11))

/-- Finite nets at a single accuracy need just one scale and a finite
initial segment. This avoids having to select a common index set of scales. -/
private theorem compact_shadow {X : Type*} [MetricSpace X] [CompleteSpace X] (x : ℕ → X)
    (h : ∀ ε > (0:ℝ), ∃ K : Set X, IsCompact K ∧
      ∀ᶠ n in atTop, ∃ y ∈ K, dist (x n) y < ε) :
    IsCompact (closure (range x)) := by
  apply isCompact_of_totallyBounded_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  refine Metric.totallyBounded_iff.mpr fun ε he => ?_
  obtain ⟨K,hK,hs⟩ := h (ε/2) (by positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hs
  obtain ⟨F,hF,hcov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (by positivity)
  refine ⟨F ∪ x '' Iio m,hF.union ((finite_Iio m).image x),?_⟩
  rintro _ ⟨n,rfl⟩
  rcases le_or_gt m n with hn|hn
  · obtain ⟨y,hy,hxy⟩ := hm n hn
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion₂.mpr ⟨z,Or.inl hz,Metric.mem_ball.mpr
      (by linarith only [dist_triangle (x n) y z,hxy,Metric.mem_ball.mp hyz])⟩
  · exact mem_iUnion₂.mpr ⟨x n,Or.inr ⟨n,hn,rfl⟩,Metric.mem_ball_self he⟩

variable {μ : ℕ → Law} {C c d : ℝ}

theorem compact (hc : 0 < c) (h : ∃ᶠ j in atTop, AtScale μ C c d j) :
    IsCompact (closure (range μ)) := by
  letI := levyProkhorov_complete Fourier
  let E := ScaledLP.homeo (Z := Fourier)
  have he : Tendsto (fun j => 3 * Real.sqrt (C * Real.exp (-c * scale j))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atBot_iff.mpr (scale_tendsto.const_mul_atTop hc)))
    simpa only [Function.comp_def, neg_mul, mul_zero, Real.sqrt_zero] using
      (((hh.const_mul C).sqrt).const_mul 3)
  have hK : IsCompact (closure (range (E.symm ∘ μ))) := by
    apply compact_shadow
    intro ε hε
    obtain ⟨j,⟨A,B,hA,_,hj⟩,ht⟩ := (h.and_eventually (he.eventually (gt_mem_nhds hε))).exists
    refine ⟨E.symm '' A,hA.image E.symm.continuous,?_⟩
    filter_upwards [hj] with n hn
    obtain ⟨ν,hν,f,hf,hb,_⟩ := hn
    exact ⟨_,⟨ν,hν,rfl⟩,hb.scaled.trans_lt ht⟩
  apply (hK.image E.continuous).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hK.image E.continuous).isClosed
  rintro _ ⟨n,rfl⟩
  exact ⟨_,subset_closure (mem_range_self (f := E.symm ∘ μ) n),E.apply_symm_apply _⟩

/-- Apply the characteristic function comparison to the two-point
space of the two laws, separated by the actual BL error. Passing to
Lévy–Prokhorov here would unnecessarily lose a square root. -/
private theorem char_error {ν ρ : Law} {r K s : ℝ} (f : Test)
    (h : RealAxis.BLBound (ν : Measure Fourier) (ρ : Measure Fourier) r)
    (hr : 0 < r) (hK : 1 ≤ K) (hs : |s| * ‖f.val‖ ≤ K) :
    ‖phase testLaw f ν s - phase testLaw f ρ s‖ ≤ 2*K*r := by
  let X := {x : ℝ // x = 0 ∨ x = r}
  let P : X → Law := fun x => if x.val = 0 then ν else ρ
  let a : X := ⟨0,Or.inl rfl⟩
  let b : X := ⟨r,Or.inr rfl⟩
  have ha : P a = ν := by simp [P,a]
  have hb : P b = ρ := by simp [P,b,hr.ne']
  have hd : dist a b = r := by
    change dist (0:ℝ) r = r
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_pos hr]
  have two (x : X) : x = a ∨ x = b :=
    x.property.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have hc : BLControl P := by
    intro x y g hg hg₁ hg₂
    rcases two x with rfl|rfl <;> rcases two y with rfl|rfl
    · simp
    · rw [ha,hb,hd]
      exact h g hg hg₁ hg₂
    · rw [hb,ha,dist_comm,hd]
      exact h.symm g hg hg₁ hg₂
    · simp
  have hh := hc.char_bound a b f.val hK hs
  rw [ha,hb,hd] at hh
  exact hh

private theorem witness_continuous (t : ℝ) :
    Continuous (fun z : Test × Law => witness (phase testLaw z.1 z.2) t) := by
  have h (s : ℝ) : Continuous (fun z : Test × Law => phase testLaw z.1 z.2 s) := by
    let E := ScaledLP.homeo (Z := Fourier)
    have hc := (ScaledLP.BL (Z := Fourier)).continuous_char s
    have hc' := hc.comp (show Continuous (fun z : Test × Law => (z.1.val,E.symm z.2))
      from (continuous_subtype_val.comp continuous_fst).prodMk (E.symm.continuous.comp continuous_snd))
    change Continuous (fun z : Test × Law =>
      charFun ((E (E.symm z.2) : Measure Fourier).map z.1.val) s) at hc'
    simp only [Homeomorph.apply_symm_apply] at hc'
    exact hc'
  exact Complex.continuous_im.comp ((h (2*t)).mul ((h t).star.pow 2))

/-- The selected witness may vary with the terminal cutoff. Keep the
dyadic scale fixed while passing to a limit of the tests. -/
private theorem nonGaussian_of_uniform {ν : Law} {t b : ℝ} (hb : b < 0)
    {B : Set Test} (hB : IsCompact B) (hμ : Tendsto μ atTop (𝓝 ν))
    (h : ∀ᶠ n in atTop, ∃ f ∈ B, witness (phase testLaw f (μ n)) t ≤ b) :
    QuadraticNonGaussian ν := by
  classical
  obtain ⟨f₀,_,_⟩ := h.exists.choose_spec
  let f (n : ℕ) := if hn : ∃ f ∈ B, witness (phase testLaw f (μ n)) t ≤ b then hn.choose else f₀
  have hf : ∀ᶠ n in atTop, f n ∈ B ∧ witness (phase testLaw (f n) (μ n)) t ≤ b := by
    filter_upwards [h] with n hn
    simp only [f,dif_pos hn]
    exact hn.choose_spec
  obtain ⟨g,_,σ,hσ,hg⟩ := hB.tendsto_subseq' (x := f)
    (hf.mono (fun _ hn => hn.1)).frequently
  have hjoint := hg.prodMk_nhds (hμ.comp hσ.tendsto_atTop)
  have hval : witness (phase testLaw g ν) t ≤ b :=
    le_of_tendsto ((witness_continuous t).continuousAt.tendsto.comp hjoint)
      (hσ.tendsto_atTop.eventually (hf.mono fun _ hn => hn.2))
  exact unscale_test ⟨g,not_gaussian_of_witness_neg (t := t) (hval.trans_lt hb)⟩

theorem limit_nonGaussian (hC : 0 < C) (hc : 0 < c) (hd : 0 < d)
    (h : ∃ᶠ j in atTop, AtScale μ C c d j)
    {ν : Law} {σ : ℕ → ℕ} (hσ : StrictMono σ) (hμ : Tendsto (μ ∘ σ) atTop (𝓝 ν)) :
    QuadraticNonGaussian ν := by
  obtain ⟨j,⟨A,B,_,hB,hj⟩,hb,hn⟩ := (h.and_eventually ((witness_budget hc hd C).and
    (scale_tendsto.eventually (eventually_ge_atTop (2:ℝ))))).exists
  let t := (scale j ^ 3)⁻¹
  let K := Real.exp (c * scale j / 2)
  let r := C * Real.exp (-c * scale j)
  have hr : 0 < r := by unfold r; positivity
  have hK : 1 ≤ K := Real.one_le_exp_iff.mpr (by have := scale_pos j; positivity)
  have ht : 2*t ≤ 1 := by
    rw [show t = 1/(scale j ^ 3) by rw [one_div], ← mul_div_assoc,
      div_le_iff₀ (pow_pos (scale_pos j) _)]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 3]
  have ht' : 0 < t := by unfold t; have := scale_pos j; positivity
  apply nonGaussian_of_uniform (t := t) (sub_neg.mpr hb) hB hμ
  filter_upwards [hσ.tendsto_atTop.eventually hj] with n he
  obtain ⟨ρ,_,f,hf,hs,hsize,hgap⟩ := he
  refine ⟨f,hf,?_⟩
  have bound (s : ℝ) (hu : |s| ≤ 1) :
      ‖phase testLaw f (μ (σ n)) s - phase testLaw f ρ s‖ ≤ 2*K*r :=
    char_error f hs hr hK ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hsize)
  have hw := le_of_abs_le (witness_error
    (fun s => norm_charFun_le_one (μ := (testLaw f ρ : Measure ℝ)) s)
    (fun s => norm_charFun_le_one (μ := (testLaw f (μ (σ n)) : Measure ℝ)) s) t)
  change witness (phase testLaw f (μ (σ n))) t ≤ 3*(2*K*r) - d / (scale j ^ 11)
  change witness (phase testLaw f ρ) t ≤ -(d / (scale j ^ 11)) at hgap
  change witness (phase testLaw f (μ (σ n))) t - witness (phase testLaw f ρ) t ≤
    ‖phase testLaw f (μ (σ n)) (2*t) - phase testLaw f ρ (2*t)‖ +
      2 * ‖phase testLaw f (μ (σ n)) t - phase testLaw f ρ t‖ at hw
  linarith only [hw,hgap,bound t (by rw [abs_of_pos ht']; linarith),
    bound (2*t) (by rw [abs_of_pos (by positivity)]; exact ht)]

end Critical.Subsequence