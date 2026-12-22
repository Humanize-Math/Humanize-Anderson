import Critical.Result
import Critical.Observable
import Critical.Third
import Critical.ShortTest

/-!
# Assembly from cubic contractions and damped nodes

The sample space V supports the auxiliary variables at each observation.
Their measures may change with the cutoff and test. In particular this
construction does not require coupling the models across different cutoffs.
-/

noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Finite data for a bounded characteristic-function test. The sign of
the third moment follows by combining the two heat contractions. -/
structure Trial (V : Type*) [MeasurableSpace V] (μ : ProbabilityMeasure ℝ) (r c : ℝ) where
  ν : ProbabilityMeasure V
  Y : V → ℝ
  measurable : Measurable Y
  modified : ProbabilityMeasure ℝ
  law : (ν : Measure V).map Y = (modified : Measure ℝ)
  shift : ℝ
  terms : Third.Contractions (ν : Measure V) Y r c
  moment : Integrable (fun x : ℝ => |x|^5) (modified : Measure ℝ)
  centered : (∫ x, x ∂(modified : Measure ℝ)) = 0
  fifth : 400*r^4*(1+∫ x, |x|^5 ∂(modified : Measure ℝ))^2 ≤ c
  short : ShortTest.Comparison ν Y μ shift r c

variable {V : Type*} [MeasurableSpace V]

def Trial.toMomentTest {μ : ProbabilityMeasure ℝ} {r c : ℝ} (t : Trial V μ r c) :
    MomentTest μ r c :=
  Third.momentTest μ t.modified t.shift t.measurable t.law t.terms
    t.moment t.centered t.fifth (t.short.compare t.measurable t.law)

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

/-- The compact set of quadratic tests can depend on the comparison
index. All constants are fixed before taking the fine-cutoff limit. -/
def CubicTrials (c : ℝ) (V : Type*) [MeasurableSpace V] : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop,
      ∃ B : Set Test, IsCompact B ∧ (∀ f ∈ B, ‖f.val‖ ≤ Real.exp (c * scale j / 2)) ∧
      ∀ᶠ n in atTop, ∃ f ∈ B, Nonempty (Trial V
        (testLaw f (e (S.coarse j (S.data (i n) (a n) j)))) (scale j)⁻¹ d)

omit [TopologicalSpace K] in
theorem trials_to_modified {c : ℝ} (h : CubicTrials e S c V) : S.ModifiedTests e c := by
  intro i a m hi hm
  obtain ⟨d,hd,hj⟩ := h i a m hi hm
  refine ⟨d,hd,?_⟩
  filter_upwards [hj] with j hB
  obtain ⟨B,hc,hb,hn⟩ := hB
  refine ⟨B,hc,hb,?_⟩
  filter_upwards [hn] with n ht
  obtain ⟨f,hf,⟨t⟩⟩ := ht
  exact ⟨f,hf,⟨t.toMomentTest⟩⟩

/-- Coefficients and screened inverse estimates for the *same*
deterministic readout at every comparison point of index j. -/
structure DampedNodes (c : ℝ) (V : Type*) [MeasurableSpace V] where
  data : ℕ → Readout.Data
  sizes : ∀ᶠ j in atTop, (data j).supBound ≤ Real.exp (c * scale j / 2) ∧
    (data j).lipBound ≤ Real.exp (c * scale j / 2)
  comparison : ∃ b H : ℝ, 0 < b ∧ 0 ≤ H ∧
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
      Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        Nonempty (Readout.Evaluation V (data j) (e (S.coarse j (S.data (i n) (a n) j)))
          (S.mass j (S.data (i n) (a n) j)) (H * Real.exp (-b * scale j)))

def DampedNodes.toMassObservable {c : ℝ} (h : DampedNodes e S c V) :
    MassObservable e S c :=
  Readout.observable V e S c h.data h.sizes h.comparison

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- The outstanding analytic inputs before the transfer argument.
The inverse law and reference width are tied to the physical model. -/
structure Construction (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X) (u : ℝ)
    (Q : ProbabilityMeasure U) (V : Type*) [MeasurableSpace V] where
  cutoff : S.cutoff = Cutoff.approach u
  law : ∀ i c, e (S.law i c) = physicalLaw φ W i c
  width : S.width = Cutoff.width
  metric : BLControl e
  approximation : S.IntervalApproximation
  compare : S.IntervalComparison Cutoff.length Cutoff.y u
  probes : ProbeControl e S Q
  rate : ℝ
  positive : 0 < rate
  error : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, S.error j ≤ C * Real.exp (-rate * scale j)
  trials : CubicTrials e S rate V
  nodes : DampedNodes e S rate V

variable {u : ℝ} {Q : ProbabilityMeasure U}

def Construction.localEstimates {φ : UnitTorusMollifier}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {e : X ≃ₜ Law} {S : Scheme Cutoff K X}
    (h : Construction φ W e S u Q V) : LocalEstimates φ W e S u Q where
  cutoff := h.cutoff
  law := h.law
  width := h.width
  metric := h.metric
  approximation := h.approximation
  compare := h.compare
  probes := h.probes
  rate := h.rate
  positive := h.positive
  error := h.error
  modified := trials_to_modified e S h.trials
  observable := DampedNodes.toMassObservable e S h.nodes

theorem theorem_1_1_of_construction [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)
    (h : Construction φ W e S u Q V)
    (b : ∀ t : ℝ, 0 < t → t < 16 → BandEstimates φ W e u t) :
    Theorem11 φ W u :=
  theorem_1_1_of_estimates φ W e S h.localEstimates b

end Critical
