import Critical.Physical

/-! A pole with positive residue in the scalar Gaussian coordinate has
infinite positive and negative first moments. -/
noncomputable section
namespace Critical.Poles
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-- A fixed positive lower bound for the mass in every sufficiently short
interval contradicts absolute continuity of a finite integral. -/
private theorem short_mass {q : ℝ → ℝ} (hq : Measurable q)
    (I : ℝ → Set ℝ) (hv : ∀ r, volume (I r) = ENNReal.ofReal r)
    {A : ℝ} (hA : 0 < A)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ I r, A/r ≤ gaussianPDFReal 0 1 z * q z) :
    (∫⁻ z, ENNReal.ofReal (q z) ∂gaussianReal 0 1) = ⊤ := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hq.ennreal_ofReal]
  by_contra hf
  have ht : Tendsto (volume ∘ I) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he : volume ∘ I = ENNReal.ofReal := funext hv
    rw [he]
    simpa using (ENNReal.continuous_ofReal.continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have ht' := tendsto_setLIntegral_zero hf ht
  have hm := ht'.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hA))
  have hr' : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, h₁, h₂⟩ := (hr'.and (hl.and hm)).exists
  have hp : 0 < r := hr
  apply (not_le_of_gt h₂)
  calc
    ENNReal.ofReal A = ∫⁻ _ in I r, ENNReal.ofReal (A/r) := by
      rw [setLIntegral_const, hv, ← ENNReal.ofReal_mul' hp.le, div_mul_cancel₀ _ hp.ne']
    _ ≤ _ := by
      apply setLIntegral_mono ((measurable_gaussianPDF _ _).mul hq.ennreal_ofReal)
      intro z hz
      change ENNReal.ofReal (A/r) ≤ gaussianPDF 0 1 z * ENNReal.ofReal (q z)
      rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      exact ENNReal.ofReal_le_ofReal (h₁ z hz)

/-- Both one-sided integrals diverge, regardless of the value assigned
to the inverse at the singular point. -/
theorem gaussian_singularity {q : ℝ → ℝ} (hq : Measurable q) {t a g C : ℝ}
    (ha : 0 < a) (hg : 0 < g)
    (h : ∀ᶠ z in 𝓝[≠] (t / g), |q z - a / (t - g*z)| ≤ C) :
    (∫⁻ z, ENNReal.ofReal (q z) ∂gaussianReal 0 1) = ⊤ ∧
    (∫⁻ z, ENNReal.ofReal (-q z) ∂gaussianReal 0 1) = ⊤ := by
  let x := t/g
  let B := gaussianPDFReal 0 1 x / 2
  have hx : g*x = t := mul_div_cancel₀ _ hg.ne'
  have hB : 0 < B := half_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hc : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hb : ∀ᶠ z in 𝓝[≠] x, B < gaussianPDFReal 0 1 z :=
    hc.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds (half_lt_self (gaussianPDFReal_pos _ _ _ one_ne_zero)))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp (h.and hb)
  let A := a/g
  have hA : 0 < A := div_pos ha hg
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < δ ∧ C*r < A/2 := by
    have ht : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) (continuous_const.mul continuous_id).continuousAt
        : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 (C*0)))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ),
      ht.eventually (gt_mem_nhds (half_pos hA))] with r hr h₁ h₂
    exact ⟨hr,h₁,h₂⟩
  have lower {r d y b : ℝ} (hr : 0 < r) (hc' : C*r < A/2)
      (hd' : 0 < d) (h₁ : d ≤ r) (h₂ : B < b) (h₃ : A/d - C ≤ y) :
      B*(A/2)/r ≤ b*y := by
    have he : A/d - C ≥ A/2/r := by
      have hl := div_le_div_of_nonneg_left hA.le hd' h₁
      have hh : C < A/2/r := (lt_div_iff₀ hr).2 hc'
      have hi : A/r = A/2/r + A/2/r := by ring
      linarith
    rw [mul_div_assoc]
    exact mul_le_mul h₂.le (he.trans h₃) (by positivity) (hB.trans h₂).le
  constructor
  · apply short_mass hq (fun r => Ioo (x-r) x) (by intro r; simp [Real.volume_Ioo])
      (mul_pos hB (half_pos hA))
    filter_upwards [hs] with r hr
    intro z hz
    obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp hz
    have hz' : z ∈ Metric.ball x δ ∩ {x}ᶜ := by
      refine ⟨?_,h₂.ne⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.2.1]
    obtain ⟨hp,hb'⟩ := hd hz'
    have he : a/(t-g*z) = A/(x-z) := by
      rw [show t-g*z = g*(x-z) by rw [mul_sub,hx], div_mul_eq_div_div]
    rw [he] at hp
    apply lower hr.1 hr.2.2 (sub_pos.mpr h₂) (by linarith) hb'
    linarith [(abs_le.mp hp).1]
  · apply short_mass hq.neg (fun r => Ioo x (x+r)) (by intro r; simp [Real.volume_Ioo])
      (mul_pos hB (half_pos hA))
    filter_upwards [hs] with r hr
    intro z hz
    obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp hz
    have hz' : z ∈ Metric.ball x δ ∩ {x}ᶜ := by
      refine ⟨?_,h₁.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.2.1]
    obtain ⟨hp,hb'⟩ := hd hz'
    have he : a/(t-g*z) = -(A/(z-x)) := by
      rw [show t-g*z = -(g*(z-x)) by rw [mul_sub,hx]; ring, div_neg,
        div_mul_eq_div_div]
    rw [he] at hp
    apply lower hr.1 hr.2.2 (sub_pos.mpr h₁) (by linarith) hb'
    linarith [(abs_le.mp hp).2]

end Critical.Poles
