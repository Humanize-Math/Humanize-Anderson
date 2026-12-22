import PaperAlignment.ShapeUniversal
import PaperAlignment.ShapeTransport
import PaperAlignment.WaveTerminal

/-! A formulation of the two shape and coupling inputs using cutoffs and
piecewise local estimates. In particular the test estimates
are imposed before passage to any limiting law. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

def Measurements (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (θ m : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∃ s : Waves.Bounds, ∀ᶠ k in atTop, ∃ i : ℕ → Cutoff,
    Tendsto i atTop (Cutoff.approach (θ-correction φ)) ∧ ∀ᶠ n in atTop,
    s.Test j k θ (physicalLaw φ W (i n) (atMass φ W (i n) m))

theorem Measurements.accurate {θ m : ℝ} (h : Measurements φ W θ m) :
    Waves.Accurate (criticalLaw φ W θ m) θ := by
  filter_upwards [h] with j hj
  obtain ⟨s,hs⟩ := hj
  apply s.rate j θ
  filter_upwards [hs] with k hk
  obtain ⟨i,hi,hb⟩ := hk
  have ht : Tendsto (fun n => (i n,atMass φ W (i n) m)) atTop
      (window φ W (θ-correction φ) (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨hi,?_⟩
    simp only [offset]
    exact tendsto_const_nhds
  exact ⟨_,((family φ W _).windowLimit.weak m).comp ht,hb⟩

theorem finite_separation (h : ∀ θ m, Measurements φ W θ m)
    {u v : ℝ} (hu : u ≠ v) (m n : ℝ) :
    (laws φ W u m : Measure Fourier) ⟂ₘ (laws φ W v n : Measure Fourier) :=
  different_u (fun _ _ => (h _ _).accurate) hu m n

theorem finite_shapes {θ : ℝ}
    (hl : VaryEndpoint.Limit ψ W (θ-correction ψ) (criticalLaw ψ W θ))
    (h : Transport φ ψ W (θ-correction φ)) :
    criticalLaw φ W θ = criticalLaw ψ W θ := by
  apply compare_shapes hl
  simpa only [sub_add_cancel] using h.comparison

end Critical.Shape
