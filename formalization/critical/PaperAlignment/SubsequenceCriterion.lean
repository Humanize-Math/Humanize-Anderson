import PaperAlignment.Subsequence
import Critical.RecordChart

/-!
Corollary `mincrit`, including a version for the anisotropic comparison
parameters of the critical window proof. Each fixed scale has its own mass
bound and its own compact family of quadratic tests.
-/
noncomputable section
namespace Critical
open Filter Topology MeasureTheory FixedMass PAM4D Set
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

/-- Relative compactness in the weak topology of laws on H^{-16}.
The non-Gaussian conclusion applies to every subsequential limit. -/
theorem mincrit (μ : ℕ → Law) {C c d : ℝ} (hC : 0 < C) (hc : 0 < c) (hd : 0 < d)
    (h : ∃ᶠ j in atTop, Subsequence.AtScale μ C c d j) :
    IsCompact (closure (range μ)) ∧
    ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ ν : Law,
      Tendsto (μ ∘ σ) atTop (𝓝 ν) → QuadraticNonGaussian ν :=
  ⟨Subsequence.compact hc h,fun _ hσ _ => Subsequence.limit_nonGaussian hC hc hd h hσ⟩

/-- The compact set of admissible comparison parameters at a single scale.
Only the values actually used by the terminal sequence need satisfy D. -/
theorem Subsequence.of_compact_parameters {Y : Type*} [TopologicalSpace Y]
    {μ : ℕ → Law} {C c d : ℝ} {j : ℕ} (p : Y → Law) {A : Set Y}
    (hA : IsCompact A) (hp : ContinuousOn p A) {B : Set Test} (hB : IsCompact B)
    (h : ∀ᶠ n in atTop, ∃ z ∈ A, ∃ f ∈ B,
      RealAxis.BLBound (μ n : Measure Fourier) (p z : Measure Fourier)
        (C * Real.exp (-c * scale j)) ∧
      ‖f.val‖ ≤ Real.exp (c * scale j / 2) ∧
      witness (phase testLaw f (p z)) ((scale j ^ 3)⁻¹) ≤ -(d / (scale j ^ 11))) :
    Subsequence.AtScale μ C c d j := by
  refine ⟨p '' A,B,hA.image_of_continuousOn hp,hB,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨z,hz,hh⟩ := hn
  exact ⟨p z,mem_image_of_mem p hz,hh⟩

/-- The comparison law is the actual anisotropic inverse at the given
record. Compactness of its image follows from the parameter box and
fixed-cutoff continuity, with no regularity assumption on the sequence
of masses. No common bound on the boxes as j varies is needed. -/
theorem mincrit_physical {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : ℕ → Cutoff) (m : ℕ → ℝ)
    {C c d : ℝ} (hC : 0 < C) (hc : 0 < c) (hd : 0 < d)
    (h : ∃ᶠ j in atTop, ∃ L : ℝ, 0 ≤ L ∧ ∃ B : Set Test, IsCompact B ∧
      ∀ᶠ n in atTop, ∃ p : Record.Point (scale j) L, ∃ f ∈ B,
        RealAxis.BLBound (physicalLaw φ W (i n) (m n) : Measure Fourier)
          (p.law φ W : Measure Fourier) (C * Real.exp (-c * scale j)) ∧
        ‖f.val‖ ≤ Real.exp (c * scale j / 2) ∧
        witness (phase testLaw f (p.law φ W)) ((scale j ^ 3)⁻¹) ≤ -(d / (scale j ^ 11))) :
    let μ := fun n => physicalLaw φ W (i n) (m n)
    IsCompact (closure (range μ)) ∧
    ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ ν : Law,
      Tendsto (μ ∘ σ) atTop (𝓝 ν) → QuadraticNonGaussian ν := by
  apply mincrit _ hC hc hd
  refine h.mono ?_
  rintro j ⟨L,hL,B,hB,hj⟩
  refine Subsequence.of_compact_parameters (fun z : Record.Box => (z.point j L hL).law φ W)
    isCompact_univ (Record.Box.law_continuous φ W j L hL).continuousOn hB ?_
  filter_upwards [hj] with n hn
  obtain ⟨p,hp⟩ := hn
  obtain ⟨z,hz,_⟩ := Record.Box.represent hL p 0 (abs_zero (α := ℝ)).le
  refine ⟨z,mem_univ _,?_⟩
  simpa only [hz] using hp

end Critical

#print axioms Critical.mincrit
#print axioms Critical.mincrit_physical