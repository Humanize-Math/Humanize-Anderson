import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Spectral transition for the fixed-mass problem

This file proves the probabilistic steps of Corollary 9.1 with the cutoff
written as `ε = exp (-L)`. The Rayleigh-quotient, Poisson intensity,
and min–max estimates are supplied for the same deterministic counterterm.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace FixedMass

noncomputable section

variable {Ω Operator : Type*} [MeasurableSpace Ω]

/-- Joint input for excluding all local modifications below the spectral threshold.
`terminalFailure` denotes the complement of the event on which the uniform
lower bound for the modified operator was proved. -/
structure PositiveSpectrumInput (μ : Measure Ω)
    (A : (ℝ → ℝ) → ℝ → Ω → Operator) (counterterm : ℝ → ℝ)
    (lowerBound : Operator → ℝ → Prop) where
  modified : ℝ → Ω → Operator
  activeCount : ℝ → Ω → ℕ
  uncovered : ℝ → Set Ω
  truncation : ℝ → Set Ω
  terminalFailure : ℝ → Set Ω
  scaleCount : ℝ → ℕ
  scaleTime : ℝ → ℕ → ℝ
  inverseVolume : ℝ → ℕ → ℝ
  rate : ℝ → ℝ
  gap : ℝ
  packingConstant : ℝ
  scaleConstant : ℝ
  margin : ℝ
  gap_pos : 0 < gap
  packing_nonneg : 0 ≤ packingConstant
  scale_nonneg : 0 ≤ scaleConstant
  margin_pos : 0 < margin
  count_integrable : ∀ L, Integrable (fun ω => (activeCount L ω : ℝ)) μ
  poisson_intensity : ∀ᶠ L in atTop,
    (∫ ω, (activeCount L ω : ℝ) ∂μ) ≤
      ∑ i ∈ Finset.range (scaleCount L),
        L ^ 2 * inverseVolume L i * Real.exp (-(rate (scaleTime L i) * L))
  scale_bounds : ∀ᶠ L in atTop,
    (scaleCount L : ℝ) ≤ scaleConstant * L ∧
      ∀ i ∈ Finset.range (scaleCount L),
        inverseVolume L i ≤ packingConstant * Real.exp (4 * (1 - scaleTime L i) * L) ∧
        4 * (1 - scaleTime L i) + margin ≤ rate (scaleTime L i)
  uncovered_tends : Tendsto (fun L => μ.real (uncovered L)) atTop (𝓝 0)
  truncation_tends : Tendsto (fun L => μ.real (truncation L)) atTop (𝓝 0)
  terminal_tends : Tendsto (fun L => μ.real (terminalFailure L)) atTop (𝓝 0)
  eq_original : ∀ᶠ L in atTop, ∀ ω, activeCount L ω = 0 →
    ω ∉ uncovered L → ω ∉ truncation L → A counterterm L ω = modified L ω
  modified_lower_bound : ∀ᶠ L in atTop, ∀ ω, ω ∉ terminalFailure L →
    lowerBound (modified L ω) gap
  measurable_lower_bound : ∀ L,
    MeasurableSet {ω | lowerBound (A counterterm L ω) gap}

private theorem tendsto_probability_of_compl {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℝ → Set Ω} (hE : ∀ L, MeasurableSet (E L))
    (h : Tendsto (fun L => μ.real (E L)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun L => μ.real (E L)) atTop (𝓝 1) := by
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h' := hconst.sub h
  rw [sub_zero] at h'
  refine h'.congr fun L => ?_
  simp [measureReal_compl (hE L)]

/-- The Poisson union bound is dominated by a cubic polynomial times an
exponentially decaying rate. -/
theorem tendsto_active_probability {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : (ℝ → ℝ) → ℝ → Ω → Operator}
    {counterterm : ℝ → ℝ} {lowerBound : Operator → ℝ → Prop}
    (h : PositiveSpectrumInput μ A counterterm lowerBound) :
    Tendsto (fun L => μ.real {ω | h.activeCount L ω ≠ 0}) atTop (𝓝 0) := by
  have hdecay : Tendsto (fun L : ℝ =>
      (h.scaleConstant * h.packingConstant) * (L ^ 3 * Real.exp (-h.margin * L)))
      atTop (𝓝 0) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 h.margin h.margin_pos
    rw [show (fun L : ℝ => L ^ (3 : ℝ) * Real.exp (-h.margin * L)) =
      (fun L : ℝ => L ^ (3 : ℕ) * Real.exp (-h.margin * L)) by
        funext L
        rw [← Real.rpow_natCast L 3]
        norm_num] at ht
    have hconst : Tendsto (fun _ : ℝ => h.scaleConstant * h.packingConstant) atTop
        (𝓝 (h.scaleConstant * h.packingConstant)) := tendsto_const_nhds
    simpa using hconst.mul ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h.poisson_intensity, h.scale_bounds, eventually_ge_atTop (0 : ℝ)]
    with L hintensity hscales hL
  have hmarkov : μ.real {ω | h.activeCount L ω ≠ 0} ≤
      ∫ ω, (h.activeCount L ω : ℝ) ∂μ := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (fun ω => Nat.cast_nonneg (h.activeCount L ω)))
      (h.count_integrable L) 1
    have hset : {ω | h.activeCount L ω ≠ 0} = {ω | (1 : ℝ) ≤ (h.activeCount L ω : ℝ)} := by
      ext ω
      simp only [mem_setOf_eq, Nat.one_le_cast, Nat.one_le_iff_ne_zero]
    rw [hset]
    simpa only [one_mul] using hm
  calc
    μ.real {ω | h.activeCount L ω ≠ 0} ≤ ∫ ω, (h.activeCount L ω : ℝ) ∂μ := hmarkov
    _ ≤ _ := hintensity
    _ ≤ ∑ _i ∈ Finset.range (h.scaleCount L),
        h.packingConstant * L ^ 2 * Real.exp (-h.margin * L) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hvolume, hrate⟩ := hscales.2 i hi
      calc
        L ^ 2 * h.inverseVolume L i * Real.exp (-(h.rate (h.scaleTime L i) * L))
            ≤ L ^ 2 * (h.packingConstant * Real.exp (4 * (1 - h.scaleTime L i) * L)) *
                Real.exp (-(h.rate (h.scaleTime L i) * L)) := by gcongr
        _ = h.packingConstant * L ^ 2 *
            Real.exp (4 * (1 - h.scaleTime L i) * L - h.rate (h.scaleTime L i) * L) := by
              rw [show 4 * (1 - h.scaleTime L i) * L - h.rate (h.scaleTime L i) * L =
                4 * (1 - h.scaleTime L i) * L + -(h.rate (h.scaleTime L i) * L) by ring,
                Real.exp_add]
              ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (mul_nonneg h.packing_nonneg (sq_nonneg L))
          nlinarith [mul_le_mul_of_nonneg_right hrate hL]
    _ = (h.scaleCount L : ℝ) * (h.packingConstant * L ^ 2 * Real.exp (-h.margin * L)) := by
      simp
    _ ≤ (h.scaleConstant * L) * (h.packingConstant * L ^ 2 * Real.exp (-h.margin * L)) :=
      mul_le_mul_of_nonneg_right hscales.1
        (mul_nonneg (mul_nonneg h.packing_nonneg (sq_nonneg L)) (Real.exp_pos _).le)
    _ = _ := by ring

/-- Below the spectral threshold, the original operator has a positive
lower bound with probability tending to one. -/
theorem positive_spectrum_with_high_probability {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : (ℝ → ℝ) → ℝ → Ω → Operator}
    {counterterm : ℝ → ℝ} {lowerBound : Operator → ℝ → Prop}
    (h : PositiveSpectrumInput μ A counterterm lowerBound) :
    ∃ c > 0, Tendsto (fun L => μ.real {ω | lowerBound (A counterterm L ω) c}) atTop (𝓝 1) := by
  refine ⟨h.gap, h.gap_pos, tendsto_probability_of_compl h.measurable_lower_bound ?_⟩
  have hbound := ((tendsto_active_probability h).add h.uncovered_tends).add
    (h.truncation_tends.add h.terminal_tends)
  simp only [add_zero] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h.eq_original, h.modified_lower_bound] with L heq hlower
  have hsubset : {ω | lowerBound (A counterterm L ω) h.gap}ᶜ ⊆
      ({ω | h.activeCount L ω ≠ 0} ∪ h.uncovered L) ∪
        (h.truncation L ∪ h.terminalFailure L) := by
    intro ω hω
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_ne_iff] at hn
    apply hω
    change lowerBound (A counterterm L ω) h.gap
    rw [heq ω hn.1.1 hn.1.2 hn.2.1]
    exact hlower ω hn.2.2
  calc
    _ ≤ _ := measureReal_mono hsubset
    _ ≤ μ.real ({ω | h.activeCount L ω ≠ 0} ∪ h.uncovered L) +
        μ.real (h.truncation L ∪ h.terminalFailure L) := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)

/-- Inputs from independent local Rayleigh tests and the min–max principle.
The Gaussian tail lower bound represents `exp (-(p + o(1)) L)`. -/
structure NegativeSpectrumInput (μ : Measure Ω)
    (A : (ℝ → ℝ) → ℝ → Ω → Operator) (counterterm : ℝ → ℝ)
    (eigenvaluesBelow : Operator → ℝ → ℕ) (θ : ℝ) where
  boxCount : ℝ → ℕ
  successProbability : ℝ → ℝ
  count : ℝ → Ω → ℕ
  packingConstant : ℝ
  rayleighRate : ℝ
  depth : ℝ
  packing_pos : 0 < packingConstant
  depth_pos : 0 < depth
  rayleigh_rate : rayleighRate < 4 - θ
  packing : ∀ᶠ L in atTop,
    packingConstant * Real.exp (4 * L) ≤ (boxCount L : ℝ)
  gaussian_tail : ∀ δ > 0, ∀ᶠ L in atTop, Real.exp (-(rayleighRate + δ) * L) ≤ successProbability L
  square_integrable : ∀ L,
    Integrable (fun ω => ((count L ω : ℝ) - (boxCount L : ℝ) * successProbability L) ^ 2) μ
  variance_le_mean : ∀ᶠ L in atTop,
    (∫ ω, ((count L ω : ℝ) - (boxCount L : ℝ) * successProbability L) ^ 2 ∂μ) ≤
      (boxCount L : ℝ) * successProbability L
  minmax : ∀ᶠ L in atTop, ∀ ω,
    count L ω ≤ eigenvaluesBelow (A counterterm L ω) (-depth * Real.exp (2 * L))
  measurable_spectrum : ∀ L, MeasurableSet {ω |
    ⌊Real.exp (θ * L)⌋₊ ≤ eigenvaluesBelow (A counterterm L ω) (-depth * Real.exp (2 * L))}

/-- The expected number of successful independent tests eventually exceeds
twice the desired threshold and tends to infinity. -/
theorem negative_expected_count {μ : Measure Ω}
    {A : (ℝ → ℝ) → ℝ → Ω → Operator} {counterterm : ℝ → ℝ}
    {eigenvaluesBelow : Operator → ℝ → ℕ} {θ : ℝ} (hθ : 0 < θ)
    (h : NegativeSpectrumInput μ A counterterm eigenvaluesBelow θ) :
    Tendsto (fun L => (h.boxCount L : ℝ) * h.successProbability L) atTop atTop ∧
      ∀ᶠ L in atTop,
        2 * Real.exp (θ * L) ≤ (h.boxCount L : ℝ) * h.successProbability L := by
  let δ : ℝ := (4 - θ - h.rayleighRate) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [h.rayleigh_rate]
  have hr : 4 - (h.rayleighRate + δ) = θ + δ := by dsimp [δ]; ring
  have hlower : ∀ᶠ L in atTop,
      h.packingConstant * Real.exp ((θ + δ) * L) ≤ (h.boxCount L : ℝ) * h.successProbability L := by
    filter_upwards [h.packing, h.gaussian_tail δ hδ] with L hp hg
    calc
      _ = (h.packingConstant * Real.exp (4 * L)) * Real.exp (-(h.rayleighRate + δ) * L) := by
        rw [mul_assoc, ← Real.exp_add, ← hr]
        congr 2
        ring
      _ ≤ _ := mul_le_mul hp hg (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hexp (r : ℝ) (hr' : 0 < r) :
      Tendsto (fun L : ℝ => h.packingConstant * Real.exp (r * L)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr')).const_mul_atTop h.packing_pos
  refine ⟨tendsto_atTop_mono' atTop hlower (hexp _ (add_pos hθ hδ)), ?_⟩
  filter_upwards [hlower, (tendsto_atTop.1 (hexp δ hδ)) 2] with L hL hlarge
  calc
    _ ≤ Real.exp (θ * L) * (h.packingConstant * Real.exp (δ * L)) := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hlarge (Real.exp_pos _).le
    _ = h.packingConstant * Real.exp ((θ + δ) * L) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := hL

/-- Above the spectral threshold, at least `floor (exp (θ L))` eigenvalues
are below `-c * exp (2L)` with probability tending to one. -/
theorem negative_spectrum_with_high_probability {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : (ℝ → ℝ) → ℝ → Ω → Operator}
    {counterterm : ℝ → ℝ} {eigenvaluesBelow : Operator → ℝ → ℕ} {θ : ℝ} (hθ : 0 < θ)
    (h : NegativeSpectrumInput μ A counterterm eigenvaluesBelow θ) :
    ∃ c > 0, Tendsto (fun L => μ.real {ω |
      ⌊Real.exp (θ * L)⌋₊ ≤ eigenvaluesBelow (A counterterm L ω) (-c * Real.exp (2 * L))}) atTop (𝓝 1) := by
  refine ⟨h.depth, h.depth_pos, tendsto_probability_of_compl h.measurable_spectrum ?_⟩
  let mean (L : ℝ) : ℝ := (h.boxCount L : ℝ) * h.successProbability L
  obtain ⟨hmean, hcount⟩ := negative_expected_count hθ h
  change Tendsto mean atTop atTop at hmean
  have hdecay : Tendsto (fun L => 4 / mean L) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => (4 : ℝ)) atTop (𝓝 4) := tendsto_const_nhds
    simpa [div_eq_mul_inv] using hconst.mul hmean.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hcount, h.variance_le_mean, h.minmax] with L hlarge hvariance hminmax
  have hm : 0 < mean L := (mul_pos (by norm_num) (Real.exp_pos (θ * L))).trans_le hlarge
  have hsubset : {ω |
      ⌊Real.exp (θ * L)⌋₊ ≤ eigenvaluesBelow (A counterterm L ω) (-h.depth * Real.exp (2 * L))}ᶜ ⊆
    {ω | (mean L / 2) ^ 2 ≤ ((h.count L ω : ℝ) - mean L) ^ 2} := by
    intro ω hω
    have hlt : h.count L ω < ⌊Real.exp (θ * L)⌋₊ :=
      lt_of_not_ge (fun hge => hω (hge.trans (hminmax ω)))
    have hreal : (h.count L ω : ℝ) < Real.exp (θ * L) :=
      (Nat.cast_lt.mpr hlt).trans_le (Nat.floor_le (Real.exp_pos _).le)
    have hcenter : mean L / 2 ≤ mean L - (h.count L ω : ℝ) := by
      change 2 * Real.exp (θ * L) ≤ mean L at hlarge
      linarith
    change (mean L / 2) ^ 2 ≤ ((h.count L ω : ℝ) - mean L) ^ 2
    rw [← neg_sq ((h.count L ω : ℝ) - mean L), neg_sub]
    exact pow_le_pow_left₀ (by positivity) hcenter _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg ((h.count L ω : ℝ) - mean L))
    (h.square_integrable L) ((mean L / 2) ^ 2)
  have hratio : μ.real {ω | (mean L / 2) ^ 2 ≤ ((h.count L ω : ℝ) - mean L) ^ 2} ≤ 4 / mean L := by
    apply (le_div_iff₀ hm).2
    have hf := hmarkov.trans hvariance
    change (mean L / 2) ^ 2 * μ.real {ω | (mean L / 2) ^ 2 ≤ ((h.count L ω : ℝ) - mean L) ^ 2}
      ≤ mean L at hf
    apply le_of_mul_le_mul_left _ hm
    nlinarith
  exact (measureReal_mono hsubset).trans hratio

end

end FixedMass
