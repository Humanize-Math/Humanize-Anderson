import FixedMass.RareHilbertSelection
import FixedMass.RareCenteredResolvent
import FixedMass.Parameters

/-! Selection at the moving critical rate. The tests need not be
orthogonal. The rate is fixed by the limiting distance to the critical
curve; multiplying it by the running variance cancels that distance. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace Topology

def rate (m : ℝ) := (8/3)*(49/50)*m

def variance (m : ℝ) := 2*Real.pi^2/m

theorem profile_size {m : ℝ} (hm : 0 < m) :
    Real.sqrt (2*rate m*variance m) ≤ (99/100)*Real.sqrt sobolevSq := by
  have hs : 0 < sobolevSq := by unfold sobolevSq; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hs.le]
  have he : 2*rate m*variance m = (49/50)*sobolevSq := by
    unfold rate variance sobolevSq
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by norm_num) hs.le

variable {Z : Type} [MeasurableSpace Z] {μ : ℕ → Measure Z} [∀ n, IsProbabilityMeasure (μ n)]
  {L m : ℕ → ℝ} {M : ℝ}

structure Projections (μ : ℕ → Measure Z) (L m : ℕ → ℝ) (M : ℝ) where
  length : Tendsto L atTop atTop
  limit : Tendsto m atTop (𝓝 M)
  pos : 0 < M
  X : ℕ → Z → ℕ → ℝ
  f : ℕ → EuclideanRealL2
  integrable : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
    Integrable (fun ω => Real.exp ((θ * L n) * ∑ i : s, (q i : ℝ) * X n ω i)) (μ n)
  quadratic : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
    mgf (fun ω => ∑ i : s, (q i : ℝ) * X n ω i) (μ n) (θ*L n) ≤
      Real.exp ((θ^2*(variance M*‖∑ i : s, (q i : ℝ) • f i‖^2)/2 + η)*L n)
  bad : ℕ → ℕ → Set Z
  negligible : ∀ k, ∃ b > rate M, ∀ᶠ n in atTop,
    μ n (bad k n) ≤ ENNReal.ofReal (Real.exp (-b*L n))

structure Selected (d : Projections μ L m M) (ρ : ℕ → ℕ) (ω : ℕ → Z)
    (h : EuclideanRealL2) : Prop where
  mono : StrictMono ρ
  size : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq
  limit : ∀ i, Tendsto (fun n => d.X (ρ n) (ω n) i) atTop (𝓝 ⟪d.f i,h⟫_ℝ)
  avoid : ∀ k, ∀ᶠ n in atTop, ω n ∉ d.bad k (ρ n)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Selected.sub {d : Projections μ L m M} {ρ : ℕ → ℕ} {ω : ℕ → Z}
    {h : EuclideanRealL2} (b : Selected d ρ ω h) {t : ℕ → ℕ} (ht : StrictMono t) :
    Selected d (ρ ∘ t) (ω ∘ t) h :=
  ⟨b.mono.comp ht,b.size,fun i => (b.limit i).comp ht.tendsto_atTop,
    fun k => ht.tendsto_atTop.eventually (b.avoid k)⟩

/-- Apply the countable-family selection theorem to any outer event,
along a sequence violating the claimed estimate. No measurability of
the supremum over possible centers is required. -/
theorem Projections.estimate (d : Projections μ L m M) (E : ℕ → Set Z)
    (exclude : ∀ ρ ω h, Selected d ρ ω h → (∀ n, ω n ∈ E (ρ n)) → False) :
    ∀ᶠ n in atTop, (μ n).real (E n) ≤ Real.exp (-(rate (m n))*L n) := by
  by_contra hf
  obtain ⟨u,hu,hu'⟩ := extraction_of_frequently_atTop (not_eventually.mp hf)
  have ht := hu.tendsto_atTop
  have hl := d.length.comp ht
  have hm : Tendsto (fun n => rate (m (u n))) atTop (𝓝 (rate M)) :=
    (d.limit.comp ht).const_mul ((8/3)*(49/50))
  have hr : ∀ a > rate M, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a*L (u n))) ≤ μ (u n) (E (u n)) := by
    intro a ha
    filter_upwards [hm.eventually (gt_mem_nhds ha),hl.eventually (eventually_ge_atTop 0)]
      with n hn hn'
    rw [← ofReal_measureReal (μ := μ (u n)) (s := E (u n)) (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hn.le) hn')).trans
      (le_of_not_ge (hu' n))
  have hp := d.pos
  have hr' : 0 ≤ rate M := by unfold rate; positivity
  have hv : 0 ≤ variance M := by unfold variance; positivity
  obtain ⟨t,ω,h,ht',he,hh,hx,hb⟩ := rareHilbertProfile_of_rational_family_mgf_and_exclusions
    (fun n => μ (u n)) (fun n => L (u n)) hl hr' hv (fun n => E (u n))
    (fun n => d.X (u n)) d.f hr (fun s q n => d.integrable s q (u n))
    (fun s q θ η hη => ht.eventually (d.quadratic s q θ η hη))
    (fun k n => d.bad k (u n)) (fun k => by
      obtain ⟨b,hb,hb'⟩ := d.negligible k
      exact ⟨b,hb,ht.eventually hb'⟩)
  exact exclude (u ∘ t) ω h ⟨hu.comp ht',hh.trans (profile_size hp),hx,hb⟩ he

end Critical.Shield.Alarm

