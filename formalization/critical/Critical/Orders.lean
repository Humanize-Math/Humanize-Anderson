import Critical.Main

/-!
The last step of §15. All orders use the same physical sample and the
same H⁻¹⁶ limit. At orders below 16 the extra input is a bound on the
physical Fourier tails. No limiting measure is part of that input.
-/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def weaken {s : ℝ} (hs : 0 ≤ s) (μ : Law) : Law :=
  μ.map (lower_continuous hs).measurable.aemeasurable

theorem weaken_continuous {s : ℝ} (hs : 0 ≤ s) : Continuous (weaken hs) :=
  ProbabilityMeasure.continuous_map (lower_continuous hs)

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- The order t law at each cutoff is supported on square summable weighted
coefficients of the actual inverse. The exceptional set can depend on z. -/
structure Realization (t : ℝ) where
  sample : Cutoff × ℝ → Ω → Fourier
  measurable : ∀ z, Measurable (sample z)
  coeff : ∀ z, ∀ᵐ ω ∂(P : Measure Ω), ∀ k : Mode, sample z ω k =
    (factor t k : ℂ) * torusOperatorKernelCoeff (inverse φ W z.1 z.2 ω) k.1 k.2

variable {φ W} {t : ℝ}

def Realization.law (r : Realization φ W t) (z : Cutoff × ℝ) : Law :=
  P.map (r.measurable z).aemeasurable

theorem Realization.compatible (r : Realization φ W t) (ht : t ≤ 16) (z : Cutoff × ℝ) :
    weaken (sub_nonneg.mpr ht) (r.law z) = actual φ W z := by
  apply Subtype.ext
  change (weaken (sub_nonneg.mpr ht) (r.law z) : Measure Fourier) = (actual φ W z : Measure Fourier)
  rw [weaken, Realization.law, actual, physicalLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (lower_continuous _).measurable (r.measurable z)]
  apply Measure.map_congr
  filter_upwards [r.coeff z] with ω hω
  ext k
  rw [Function.comp_apply, lower_apply, hω, ← mul_assoc, ← Complex.ofReal_mul,
    ← factor_add, sub_add_cancel, kernel, kernel16_apply]

variable (φ W)

def weakerRealization (ht : 16 ≤ t) : Realization φ W t where
  sample z ω := lower (sub_nonneg.mpr ht) (kernel φ W z.1 z.2 ω)
  measurable z := (lower_continuous _).measurable.comp (kernel_measurable φ W z.1 z.2)
  coeff z := by
    filter_upwards with ω
    intro k
    rw [lower_apply, kernel, kernel16_apply, ← mul_assoc, ← Complex.ofReal_mul,
      ← factor_add, sub_add_cancel]

theorem weaker_law (ht : 16 ≤ t) (z : Cutoff × ℝ) :
    (weakerRealization φ W ht).law z = weaken (sub_nonneg.mpr ht) (actual φ W z) := by
  apply Subtype.ext
  change ((weakerRealization φ W ht).law z : Measure Fourier) =
    (weaken (sub_nonneg.mpr ht) (actual φ W z) : Measure Fourier)
  rw [weaken, Realization.law, actual, physicalLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (lower_continuous _).measurable (kernel_measurable φ W z.1 z.2)]
  rfl

variable {X : Type*} [MetricSpace X] (e : X ≃ₜ Law)

/-- At each positive order below 16, an arbitrarily accurate finite
projection suffices. The input supplies only finite-cutoff laws. -/
structure FourierTails (u : ℝ) (t : ℝ) where
  realization : Realization φ W t
  projection : ℕ → Law → Law
  continuous : ∀ n, Continuous (projection n)
  tail : ∀ m δ, 0 < δ → ∃ n, ∀ᶠ z in window φ W u (𝓝 m),
    dist (e.symm (realization.law z)) (e.symm (projection n (actual φ W z))) ≤ δ

/-- Weak convergence in the required order, with equality of the pushforward
limits. The choice of realization is independent of the limiting mass. -/
def InOrder (u : ℝ) (ν : ℝ → Law) (t : ℝ) : Prop :=
  ∃ r : Realization φ W t, ∀ m, ∃ μ : Law,
    Tendsto r.law (window φ W u (𝓝 m)) (𝓝 μ) ∧
    ((∃ h : t ≤ 16, weaken (sub_nonneg.mpr h) μ = ν m) ∨
     (∃ h : 16 ≤ t, μ = weaken (sub_nonneg.mpr h) (ν m)))

variable {u : ℝ} {ν : ℝ → Law}

theorem improve_order [CompleteSpace X] (hν : WindowLimit φ W u ν)
    (ht : t < 16) (b : FourierTails φ W e u t) : InOrder φ W u ν t := by
  let down := weaken (sub_nonneg.mpr ht.le)
  let p := fun z => e.symm (b.realization.law z)
  let weak := fun x => e.symm (down (e x))
  let tr := fun n x => e.symm (b.projection n (e x))
  have hw : Continuous weak :=
    e.symm.continuous.comp ((weaken_continuous _).comp e.continuous)
  have he (z) : weak (p z) = e.symm (actual φ W z) := by
    simp only [weak, p, down, e.apply_symm_apply, b.realization.compatible ht.le]
  refine ⟨b.realization, fun m => ?_⟩
  have hp : Tendsto (weak ∘ p) (window φ W u (𝓝 m)) (𝓝 (e.symm (ν m))) := by
    simp only [Function.comp_def, he]
    exact (e.symm.continuous.tendsto _).comp (hν.weak m)
  have htail : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ᶠ z in window φ W u (𝓝 m),
      dist (p z) (tr n (weak (p z))) ≤ δ := by
    intro δ hδ
    simp only [he, tr, e.apply_symm_apply]
    exact b.tail m δ hδ
  obtain ⟨y,hy,hy'⟩ := sobolev_upgrade weak hw tr (fun n =>
    e.symm.continuous.comp ((b.continuous n).comp e.continuous)) hp htail
  refine ⟨e y,?_,Or.inl ⟨ht.le,e.symm.injective hy⟩⟩
  simpa only [Function.comp_def, p, e.apply_symm_apply] using (e.continuous.tendsto y).comp hy'

theorem lower_order (hν : WindowLimit φ W u ν) (ht : 16 ≤ t) : InOrder φ W u ν t := by
  refine ⟨weakerRealization φ W ht, fun m => ⟨_, ?_, Or.inr ⟨ht,rfl⟩⟩⟩
  have h := ((weaken_continuous (sub_nonneg.mpr ht)).tendsto _).comp (hν.weak m)
  exact h.congr' (Eventually.of_forall fun z => (weaker_law φ W ht z).symm)

/-- Theorem 1.1 conditional on the physical estimates and finite Fourier
tails. All quantification in the conclusion concerns the original operator. -/
theorem critical_window [CompleteSpace X]
    {K : Type*} [TopologicalSpace K] [FirstCountableTopology K] [CompactSpace K]
    (S : Scheme Cutoff K X) (h : PhysicalEstimates φ W e S u)
    (b : ∀ t : ℝ, 0 < t → t < 16 → FourierTails φ W e u t) :
    ∃ ν, WindowLimit φ W u ν ∧ ∀ t : ℝ, 0 < t → InOrder φ W u ν t := by
  obtain ⟨ν,hν⟩ := critical_window_16 φ W e S h
  refine ⟨ν,hν,?_⟩
  intro t ht
  rcases lt_or_ge t 16 with h₁ | h₁
  · exact improve_order φ W e hν h₁ (b t ht h₁)
  · exact lower_order φ W hν h₁

end Critical
