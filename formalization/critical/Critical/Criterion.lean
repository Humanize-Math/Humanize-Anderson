import Critical.Comparison
import Critical.Transfer
import Critical.Tests
import Critical.Sobolev

/-! Theorem (transfer), with E separated. The only use of non-Gaussianity
in the centering argument is to rule out zero detector expectation. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Critical.Scheme
variable {I K X F : Type*} [TopologicalSpace K] [MetricSpace X]
    [TopologicalSpace F] (S : Scheme I K X) (D : X → ℝ)
    (T : F → X → ProbabilityMeasure ℝ)

structure Estimates (u : ℝ) : Prop where
  approximation : S.Approximation
  comparison : S.FiniteComparison u
  test : S.TestEstimate T
  escape : ∀ (i : ℕ → I) (a : ℕ → ℝ), Tendsto i atTop S.cutoff →
    Tendsto (fun n => |a n|) atTop atTop →
    Tendsto (fun n => D (S.displaced (i n) (a n))) atTop (𝓝 0)

/-- D is a bounded continuous detector of nonzero laws. -/
structure Detector : Prop where
  cont : Continuous D
  positive : ∀ μ, NonGaussian T μ → 0 < D μ
  finite : ∀ i, Continuous (D ∘ S.law i) ∧ ∀ x, D (S.law i x) ∈ Set.Ioc (0:ℝ) 1

variable [FirstCountableTopology F] [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]

theorem criterion {u : ℝ} (hd : S.Detector D T) (h : S.Estimates D T u)
    (hne : ∃ i : ℕ → I, Tendsto i atTop S.cutoff) :
    ∃ ν, S.Limit D ν ∧ (∀ m, NonGaussian T (ν m)) ∧ (S.Readout → Function.Injective ν) := by
  have hc := S.rigidity h.approximation h.comparison
  have hng : ∀ ⦃p μ⦄, S.Represents p μ → NonGaussian T μ :=
    fun _ _ hp => S.nonGaussian T h.approximation h.test hp
  have hD : S.Detection D :=
    ⟨hd.cont,hd.finite,fun _ μ hp => hd.positive μ (hng hp),h.escape⟩
  obtain ⟨ν,hν⟩ := S.transfer D h.approximation hc hD hne
  refine ⟨ν,hν,?_,fun he => hν.injective (S.identifies h.approximation he)⟩
  intro m
  obtain ⟨_,hp⟩ := hν.represented m
  exact hng hp

end Critical.Scheme
