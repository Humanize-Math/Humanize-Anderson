import Critical.Orders
import Critical.Decay
import Critical.Escape
import Critical.Intervals
import Critical.MomentTest

/-!
Section 16. Assembly from shorter-scale inputs. Every field of the
structures below is a hypothesis, including all physical estimates.
Neither a law at infinite cutoff nor a limit of mass coordinates is supplied.
-/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

/-- Real-valued observable after symmetrization. Its accuracy on the
recorded parameters and its Lipschitz norm have independent exponents. -/
structure MassObservable (c : ℝ) where
  J : ℕ → Fourier → ℝ
  continuous : ∀ j, Continuous (J j)
  bound : ∀ j z, |J j z| ≤ Real.exp (c * scale j / 2)
  lip : ∀ j z w, |J j z - J j w| ≤ Real.exp (c * scale j / 2) * dist z w
  accuracy : ∃ b H : ℝ, 0 < b ∧ 0 ≤ H ∧
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
      Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        |(∫ z, J j z ∂(e (S.coarse j (S.data (i n) (a n) j)) : Measure Fourier)) -
          S.mass j (S.data (i n) (a n) j)| ≤ H * Real.exp (-b * scale j)

/-- Moment and continuation estimates on the independent test space U. -/
structure ProbeControl {U : Type*} [MeasurableSpace U] (Q : ProbabilityMeasure U) where
  q : Fourier → U → ℝ
  measurable : Measurable (Function.uncurry q)
  constant : ℝ
  large : 1 ≤ constant
  moments : ∀ i a, ∀ᵐ x ∂(e (S.displaced i a) : Measure Fourier),
    ProbeMoments (Q : Measure U) (q x) ‖to94 x‖ constant
  reaches : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ), Tendsto i atTop S.cutoff →
    ∀ᵐ w ∂(Q : Measure U), ∃ A η c : ℝ, 0 < A ∧ 0 < η ∧ 0 < c ∧
      Paths.Reaches A η c a (fun n => probeTest (e (S.displaced (i n) (a n))) q w)

/-- The finite-scale hypotheses left for the model. The law and width
identifications tie the scheme to exactly the original physical inverse. -/
structure LocalEstimates (u : ℝ) {U : Type*} [MeasurableSpace U] (Q : ProbabilityMeasure U) where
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
  modified : S.ModifiedTests e rate
  observable : MassObservable e S rate

variable {u : ℝ} {U : Type*} [MeasurableSpace U] {Q : ProbabilityMeasure U}

theorem physical_estimates (h : LocalEstimates φ W e S u Q) :
    PhysicalEstimates φ W e S u := by
  obtain ⟨C,hC,herr⟩ := h.error
  obtain ⟨b,H,hb,hH,hread⟩ := h.observable.accuracy
  refine ⟨h.cutoff,h.law,h.width,
    ⟨S.approximation_of_strips h.approximation, S.comparison_of_strips h.compare,
      S.test_of_moments e h.metric h.positive herr h.modified,?_⟩,
    S.readout_of_BL h.metric h.observable.J h.observable.continuous h.positive hb hC hH
      herr h.observable.bound h.observable.lip hread⟩
  intro i a hi ha
  exact quadratic_escape_of_paths (fun n => e (S.displaced (i n) (a n))) (Q : Measure U)
    h.probes.q h.probes.measurable h.probes.large (fun n => h.probes.moments _ _)
    ha (h.probes.reaches i a hi)

theorem critical_window_of_local_estimates [CompactSpace K] [FirstCountableTopology K]
    [CompleteSpace X] (h : LocalEstimates φ W e S u Q)
    (b : ∀ t : ℝ, 0 < t → t < 16 → FourierTails φ W e u t) :
    ∃ ν, WindowLimit φ W u ν ∧ ∀ t : ℝ, 0 < t → InOrder φ W u ν t :=
  critical_window φ W e S (physical_estimates φ W e S h) b

end Critical
