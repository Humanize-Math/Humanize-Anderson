import PaperAlignment.VaryEndpointBands
import PaperAlignment.VaryEndpointCubic

/-! Compactness and uniform detection on adaptive terminal intervals.
The limit theorem here concerns arbitrary convergent subsequences and
does not identify the limit. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance matrixDetectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


open Method.Vary.MatrixStart Shooting
variable {φ W u d} 
  {x : ℕ → VaryEndpoint.Frame}


open Set
structure Detected
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (x : ℕ → VaryEndpoint.Frame) (I : ℕ → Interval) : Prop where
  ordered : ∀ n, (I n).1 < (I n).2
  compact : IsCompact (closure (⋃ n, (x n).law φ W '' points (I n)))
  cluster : ∀ {σ : ℕ → ℕ} {c : ℕ → ℝ} {ν : Law},
    Tendsto σ atTop atTop → (∀ᶠ n in atTop, c n ∈ points (I (σ n))) →
    Tendsto (fun n => (x (σ n)).law φ W (c n)) atTop (𝓝 ν) → NonGaussian testLaw ν

variable {s m} {I : ℕ → Interval}

theorem Certified.detected {J A D : ℝ} {k : ℕ}
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (ha : 0 < α) (h : Certified φ W d s m B J A) (ho : ∀ n, (I n).1 < (I n).2)
    (hv : ∀ᶠ n in atTop, ∀ z ∈ points (I n), Verified φ W m B J A D α k (x n) z) :
    Detected φ W x I := by
  refine ⟨ho,compact_dyadic hw I k (D := D) ha ?_,?_⟩
  · filter_upwards [hv] with n hn z hz j hj hl
    obtain ⟨w,_,hd⟩ := hn z hz j hj hl
    exact ⟨_,mem_range_self w,hd⟩
  · intro σ c ν hσ hz hν
    apply h.cluster (x := x ∘ σ) (c := c) (D := D) (k := k) ha
      ((MatrixStart.last hw).comp hσ) _ hν
    filter_upwards [hσ.eventually hv,hz] with n hn hn'
    exact hn _ hn'

theorem Detected.lower (h : Detected φ W x I) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ points (I n), δ ≤ score ((x n).law φ W z) := by
  by_contra! hno
  have he (j : ℕ) : ∃ n ≥ j, ∃ z ∈ points (I n),
      score ((x n).law φ W z) < 1 / ((j : ℝ) + 1) := by
    by_contra! hle
    exact hno _ (by positivity : 0 < 1 / ((j:ℝ)+1)) ((eventually_ge_atTop j).mono hle)
  choose σ hσ c hc hc' using he
  let y (j : ℕ) := (x (σ j)).law φ W (c j)
  have hy (j : ℕ) : y j ∈ closure (⋃ n, (x n).law φ W '' points (I n)) :=
    subset_closure (mem_iUnion.mpr ⟨σ j,c j,hc j,rfl⟩)
  obtain ⟨ν,_,τ,hτ,ht⟩ := h.compact.tendsto_subseq hy
  have hσ' := tendsto_atTop_mono hσ tendsto_id
  have hp := score_positive ν (h.cluster (σ := σ ∘ τ) (c := c ∘ τ) (hσ'.comp hτ.tendsto_atTop)
    (.of_forall fun j => hc (τ j)) ht)
  have hscore := (score_cont.tendsto _).comp ht
  have ht' := tendsto_one_div_add_atTop_nhds_zero_nat.comp hτ.tendsto_atTop
  exact not_le.mpr hp (le_of_tendsto_of_tendsto hscore ht' (.of_forall fun j => (hc' (τ j)).le))

end Critical.Trajectory.Chart
