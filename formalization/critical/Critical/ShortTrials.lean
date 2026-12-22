import Critical.ShortPath
import Critical.Construction

/-! §13. The short test, its translates and the scalar observation use
one vector. The modified law is a push-forward on the same Gaussian
product as the real inverse. There is no moment hypothesis on that
inverse. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

structure Observation (Z : Type*) [MeasurableSpace Z] (μ : Law) (p : Translates)
    (N d : ℝ) where
  B : ℝ
  ξ : ℝ
  a : ℝ
  spec : Projected Z μ B ξ a N
  Y : Z × ℝ → ℝ
  shift : ℝ
  measurable : Measurable Y
  path : Coupling spec p (Real.exp (-20*spec.β*N)) N⁻¹ d Y shift
  terms : Third.Contractions (normalProduct spec.model.p : Measure (Z × ℝ)) Y N⁻¹ d
  moment : Integrable (fun x => |Y x|^5) (normalProduct spec.model.p : Measure (Z × ℝ))
  centered : (∫ x, Y x ∂(normalProduct spec.model.p : Measure (Z × ℝ))) = 0
  fifth : 400*(N⁻¹)^4*(1+∫ x, |Y x|^5 ∂(normalProduct spec.model.p : Measure (Z × ℝ)))^2 ≤ d

variable {Z : Type*} [MeasurableSpace Z] {μ : Law} {p : Translates} {N d : ℝ}

def Observation.trial (h : Observation Z μ p N d)
    (ℓ : Test) (hℓ : ∀ R, ℓ.val (kernel16 R) = p.eval R 0) :
    Trial (Z × ℝ) (testLaw ℓ μ) N⁻¹ d where
  ν := normalProduct h.spec.model.p
  Y := h.Y
  measurable := h.measurable
  modified := (normalProduct h.spec.model.p).map h.measurable.aemeasurable
  law := (ProbabilityMeasure.toMeasure_map _ h.measurable.aemeasurable).symm
  shift := h.shift
  terms := h.terms
  moment := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      h.measurable.aemeasurable).mpr h.moment
  centered := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map h.measurable.aemeasurable
      (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable]
    exact h.centered
  fifth := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map h.measurable.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    exact h.fifth
  short := h.path.comparison ℓ hℓ

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    (e : X ≃ₜ Law) (S : Scheme Cutoff K X)

/-- At a fixed scale all parameter values are allowed to share a
compact parameter set K. The test parameters themselves may vary
arbitrarily with the recorded point. -/
def Experiments (c : ℝ) (Z : Type*) [MeasurableSpace Z] : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∃ b C d : ℝ, 0 < b ∧ 18*b < c/2 ∧ 0 < d ∧ ∀ᶠ j in atTop,
      ∃ f : Family K (Real.exp (-b*scale j)) C,
        ∀ᶠ n in atTop, ∃ p : K, Nonempty (Observation Z
          (e (S.coarse j (S.data (i n) (a n) j))) (f.translates p) (scale j) d)

variable [CompactSpace K] {e S} {c : ℝ}
theorem Experiments.trials (h : Experiments e S c Z) :
    CubicTrials e S c (Z × ℝ) := by
  intro i a m hi hm
  obtain ⟨b,C,d,_,hs,hd,hj⟩ := h i a m hi hm
  refine ⟨d,hd,?_⟩
  filter_upwards [hj,scale_tendsto.eventually (norm_budget C hs)] with j h₁ h₂
  obtain ⟨f,hf⟩ := h₁
  refine ⟨Set.range f.test,f.compact,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (f.norm p).trans h₂
  · filter_upwards [hf] with n hn
    obtain ⟨p,⟨hp⟩⟩ := hn
    exact ⟨f.test p,Set.mem_range_self p,⟨hp.trial _ (f.eval_zero p)⟩⟩
end Critical.ShortTest
