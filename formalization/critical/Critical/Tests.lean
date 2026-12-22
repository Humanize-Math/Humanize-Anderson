import Critical.Families
import Critical.Witness
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Conditions D and E. Tests are transferred to the terminal law only
after choosing one fixed observation scale. -/
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Critical

variable {F X : Type*} (T : F → X → ProbabilityMeasure ℝ)

def NonGaussian (μ : X) : Prop :=
  ∃ f, ∀ (m : ℝ) (v : ℝ≥0), (T f μ : Measure ℝ) ≠ gaussianReal m v

def phase (f : F) (μ : X) := charFun (T f μ : Measure ℝ)

namespace Scheme
variable {I K : Type*} [TopologicalSpace K] [MetricSpace X]
    (S : Scheme I K X) [TopologicalSpace F]

/-- At each sufficiently large fixed scale the two-frequency error is
less than a third of the witness gap. This form also allows varying tests. -/
def TestEstimate : Prop :=
  ∀ (i : ℕ → I) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∀ᶠ j in atTop, ∃ (B : Set F) (t d e : ℝ), IsCompact B ∧ 3*e < d ∧
      Continuous (fun z : F × X => witness (phase T z.1 z.2) t) ∧
      (∀ f ∈ B, ∀ μ ν : X, dist ν μ ≤ S.error j →
        ‖phase T f ν t - phase T f μ t‖ ≤ e ∧
        ‖phase T f ν (2*t) - phase T f μ (2*t)‖ ≤ e) ∧
      ∀ᶠ n in atTop, ∃ f ∈ B,
        witness (phase T f (S.coarse j (S.data (i n) (a n) j))) t ≤ -d

theorem nonGaussian [FirstCountableTopology F] (ha : S.Approximation)
    (ht : S.TestEstimate T) {p : ℕ → K} {μ : X} (hp : S.Represents p μ) :
    NonGaussian T μ := by
  obtain ⟨⟨i,a,m,hi,ha',hp'⟩,hrep⟩ := hp
  obtain ⟨j,hj,B,t,d,e,hB,he,hcont,hLip,hneg⟩ :=
    (hrep.and (ht i a m hi ha')).exists
  have hf : ∀ᶠ n in atTop, ∃ f, f ∈ B ∧
      witness (phase T f (S.coarse j (S.data (i n) (a n) j))) t ≤ -d := hneg
  obtain ⟨f₀,_,_⟩ := hf.exists.choose_spec
  classical
  let f (n : ℕ) := if h : ∃ f ∈ B,
      witness (phase T f (S.coarse j (S.data (i n) (a n) j))) t ≤ -d
    then h.choose else f₀
  have hf' : ∀ᶠ n in atTop, f n ∈ B ∧
      witness (phase T (f n) (S.coarse j (S.data (i n) (a n) j))) t ≤ -d := by
    filter_upwards [hf] with n hn
    simp only [f, dif_pos hn]
    exact hn.choose_spec
  obtain ⟨g,hg,σ,hσ,hlim⟩ := hB.tendsto_subseq' (x := f)
    (hf'.mono (fun _ hn => hn.1)).frequently
  have hco := (ha.coarse_cont j).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hp' j)
  have hjoint := hlim.prodMk_nhds (hco.comp hσ.tendsto_atTop)
  have hval : witness (phase T g (S.coarse j (p j))) t ≤ -d :=
    le_of_tendsto (hcont.continuousAt.tendsto.comp hjoint)
      (hσ.tendsto_atTop.eventually (hf'.mono fun _ hn => hn.2))
  obtain ⟨h₁,h₂⟩ := hLip g hg _ _ hj
  refine ⟨g, not_gaussian_of_witness_neg (t := t) ?_⟩
  exact witness_neg_of_close (fun s => norm_charFun_le_one (μ := (T g _ : Measure ℝ)) s)
    (fun s => norm_charFun_le_one (μ := (T g μ : Measure ℝ)) s) hval h₁ h₂ he

/-- At scale j, J j is expectation of the readout as a function of the law.
The same small bound absorbs both the approximation and transport errors. -/
def Readout : Prop :=
  ∃ (J : ℕ → X → ℝ) (r : ℕ → ℝ),
    (∀ j, Continuous (J j)) ∧ Tendsto r atTop (𝓝 0) ∧
    (∀ᶠ j in atTop, ∀ μ ν, dist μ ν ≤ S.error j → |J j μ - J j ν| ≤ r j) ∧
    ∀ (i : ℕ → I) (a : ℕ → ℝ) (m : ℝ),
      Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        |J j (S.coarse j (S.data (i n) (a n) j)) - S.mass j (S.data (i n) (a n) j)| ≤ r j

theorem identifies (ha : S.Approximation) (he : S.Readout) : S.Identifies := by
  obtain ⟨J,r,hJ,hr,hosc,hread⟩ := he
  have key {p : ℕ → K} {μ : X} (hp : S.Represents p μ) :
      ∀ᶠ j in atTop, |J j μ - S.mass j (p j)| ≤ 2 * r j := by
    obtain ⟨⟨i,a,m,hi,hm,hl⟩,hrep⟩ := hp
    filter_upwards [hrep,hosc,hread i a m hi hm] with j hj ho hb
    have ht := tendsto_pi_nhds.mp hl j
    have h₁ := ((hJ j).comp (ha.coarse_cont j)).continuousAt.tendsto.comp ht
    have h₂ := (ha.mass_cont j).continuousAt.tendsto.comp ht
    have hh : |J j (S.coarse j (p j)) - S.mass j (p j)| ≤ r j :=
      le_of_tendsto (h₁.sub h₂).abs hb
    rw [two_mul]
    exact (abs_sub_le _ (J j (S.coarse j (p j))) _).trans (add_le_add (ho _ _ hj) hh)
  intro p q μ hp hq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [key hp, key hq, hr.eventually (gt_mem_nhds (show 0 < ε/4 by linarith))]
    with j h₁ h₂ h₃
  rw [Real.dist_eq, sub_zero, delta]
  rw [abs_sub_comm] at h₂
  linarith [abs_sub_le (S.mass j (q j)) (J j μ) (S.mass j (p j))]

end Scheme
end Critical
