import PaperAlignment.SingleConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Part II, §19. Uniform Borel decoding from pointwise-in-law estimates.
The outer index selects a common countable list of exponents. Each individual
law needs only a tail of that list. No common exceptional set is required. -/
noncomputable section
namespace Critical.Single
open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X]

def calibration (ν : ℝ → ℝ → ProbabilityMeasure X) (J : ℕ → ℕ → X → ℝ)
    (j k : ℕ) (u : ℝ) : ℝ := ∫ x, J j k x ∂(ν u 0 : Measure X)

def theta (T : ℕ → ℕ → X → ℝ) : X → ℝ :=
  readLimit (fun j => readLimit (T j))

/-- The calibration is evaluated at the recovered parameter itself. -/
def decode (ν : ℝ → ℝ → ProbabilityMeasure X) (T J : ℕ → ℕ → X → ℝ) (x : X) : ℝ × ℝ :=
  (theta T x, readLimit (fun j => readLimit
    (fun k y => J j k y - calibration ν J j k (theta T y))) x)

def Estimates (ν : ℝ → ℝ → ProbabilityMeasure X) (T J : ℕ → ℕ → X → ℝ)
    (u m : ℝ) (j : ℕ) : Prop :=
  let μ := (ν u m : Measure X)
  Summable (fun k => ∫ x, min 1 |T j k x - u| ∂μ) ∧
  (∀ k, Integrable (J j k) μ) ∧
  Summable (fun k => ∫ x, |J j k x - ∫ y, J j k y ∂μ| ∂μ) ∧
  Tendsto (fun k => (∫ x, J j k x ∂μ) - calibration ν J j k u) atTop (𝓝 m)

def Recovers (ν : ℝ → ℝ → ProbabilityMeasure X) (D : X → ℝ × ℝ) : Prop :=
  Measurable D ∧ ∀ u m, ∀ᵐ x ∂(ν u m : Measure X), D x = (u,m)

def Singular (ν : ℝ → ℝ → ProbabilityMeasure X) : Prop :=
  ∀ ⦃u m v n : ℝ⦄, (u,m) ≠ (v,n) → (ν u m : Measure X) ⟂ₘ (ν v n : Measure X)

variable {ν : ℝ → ℝ → ProbabilityMeasure X} {T J : ℕ → ℕ → X → ℝ}

theorem measurable_decode (ht : ∀ j k, Measurable (T j k))
    (hj : ∀ j k, Measurable (J j k)) (hb : ∀ j k, Measurable (calibration ν J j k)) :
    Measurable (decode ν T J) := by
  have h : Measurable (theta T) := measurable_readLimit (fun j => measurable_readLimit (ht j))
  exact h.prodMk (measurable_readLimit (fun j => measurable_readLimit (fun k =>
    (hj j k).sub ((hb j k).comp h))))

theorem ae_decode (ht : ∀ j k, Measurable (T j k)) (hj : ∀ j k, Measurable (J j k))
    {u m : ℝ} (h : ∀ᶠ j in atTop, Estimates ν T J u m j) :
    ∀ᵐ x ∂(ν u m : Measure X), decode ν T J x = (u,m) := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.1 h
  have h₁ (j : ℕ) : ∀ᵐ x ∂(ν u m : Measure X), j₀ ≤ j →
      readLimit (T j) x = u ∧
      Tendsto (fun k => J j k x - calibration ν J j k u) atTop (𝓝 m) := by
    by_cases hj₀ : j₀ ≤ j
    · obtain ⟨hs,hi,hc,hm⟩ := h₀ j hj₀
      filter_upwards [ae_of_summable_clipped (ht j) hs, ae_mass (hj j) hi hc hm] with x hx hy
      exact fun _ => ⟨readLimit_eq hx, hy⟩
    · exact Eventually.of_forall fun _ h' => (hj₀ h').elim
  filter_upwards [ae_all_iff.2 h₁] with x hx
  have he : theta T x = u := by
    apply readLimit_eq
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨j₀,fun j hj₀ => (hx j hj₀).1.symm⟩)
  refine Prod.ext he ?_
  apply readLimit_eq
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨j₀,?_⟩)
  intro j hj₀
  change m = readLimit (fun k y => J j k y - calibration ν J j k (theta T y)) x
  symm
  apply readLimit_eq
  simpa only [he] using (hx j hj₀).2

theorem Recovers.singular {D : X → ℝ × ℝ} (h : Recovers ν D) : Singular ν := by
  intro u m v n hne
  refine ⟨D ⁻¹' {(v,n)},h.1 (measurableSet_singleton _),?_,?_⟩
  · have hn : ∀ᵐ x ∂(ν u m : Measure X), D x ≠ (v,n) :=
      (h.2 u m).mono fun x hx => hx.symm ▸ hne
    simpa only [ae_iff, not_not, Set.preimage, Set.mem_singleton_iff] using hn
  · exact ae_iff.mp (h.2 v n)

theorem sample_recovery (ht : ∀ j k, Measurable (T j k)) (hj : ∀ j k, Measurable (J j k))
    (hb : ∀ j k, Measurable (calibration ν J j k))
    (h : ∀ u m, ∀ᶠ j in atTop, Estimates ν T J u m j) :
    Recovers ν (decode ν T J) ∧ Singular ν := by
  have hr : Recovers ν (decode ν T J) :=
    ⟨measurable_decode ht hj hb,fun u m => ae_decode ht hj (h u m)⟩
  exact ⟨hr,hr.singular⟩

end Critical.Single
