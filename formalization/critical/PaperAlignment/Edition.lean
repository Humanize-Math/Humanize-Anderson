import PaperAlignment.Main

/-! Literal mass parametrization and simultaneous conclusions of the revised paper.
The noise realization in the second clause is arbitrary. No finite-scale estimate
or literature theorem is an argument of the final result. -/
noncomputable section
namespace Critical.Paper.Edition
open ProbabilityTheory PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass NNReal InnerProductSpace ContDiff Critical.Native
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
variable (φ : UnitTorusMollifier)
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def SmoothWitness (μ : Law) : Prop :=
  ∃ (F : C(UnitTorus, ℝ)) (f : UnitTorusL2) (T : Fourier →L[ℝ] ℝ),
    ContDiff ℝ ∞ (fun x : Coordinates 4 => F (torusProjection4 1 x)) ∧
    (∀ᵐ x ∂(volume : Measure UnitTorus), f x = (F x : ℂ)) ∧
    (∀ R : UnitTorusOperator, T (kernel16 R) = (⟪f, R f⟫_ℂ).re) ∧
    ∀ (m : ℝ) (v : ℝ≥0), (μ : Measure Fourier).map T ≠ gaussianReal m v

theorem smooth_iff (μ : Law) : SmoothWitness μ ↔ QuadraticNonGaussian μ := by
  constructor
  · rintro ⟨F,f,T,hF,hf,hT,h⟩
    exact ⟨f,T,(SmoothReal.iff_representative f).mpr ⟨F,hF,hf⟩,hT,h⟩
  · rintro ⟨f,T,hf,hT,h⟩
    obtain ⟨F,hF,hf'⟩ := (SmoothReal.iff_representative f).mp hf
    exact ⟨F,f,T,hF,hf',hT,h⟩

/-- This equivalence holds even for arbitrary filters and variable cutoff laws. -/
theorem mass_window_iff {I : Type*} {l : Filter I} (i : I → Cutoff) (c : I → ℝ) (m : ℝ) :
    Tendsto (fun j => Real.log (1 / (i j).ε) ^ (1/4 : ℝ) * (c j - referenceMass φ W (i j))) l (𝓝 m) ↔
    ∃ r : I → ℝ, Tendsto r l (𝓝 0) ∧
      ∀ᶠ j in l, c j = referenceMass φ W (i j) +
        Real.log (1 / (i j).ε) ^ (-(1/4 : ℝ)) * (m + r j) := by
  have hp (j : I) : 0 < Real.log (1 / (i j).ε) := (i j).length_pos
  constructor
  · intro h
    refine ⟨fun j => Real.log (1 / (i j).ε) ^ (1/4 : ℝ) *
      (c j - referenceMass φ W (i j)) - m, ?_, Eventually.of_forall fun j => ?_⟩
    · simpa only [sub_self] using h.sub (tendsto_const_nhds (x := m))
    · have hp' := (Real.rpow_pos_of_pos (hp j) (1/4 : ℝ)).ne'
      rw [Real.rpow_neg (hp j).le, add_sub_cancel, inv_mul_cancel_left₀ hp']
      ring
  · rintro ⟨r, hr, he⟩
    have hm : Tendsto (fun j => m + r j) l (𝓝 m) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := m)).add hr
    apply hm.congr'
    filter_upwards [he] with j hj
    have hp' := (Real.rpow_pos_of_pos (hp j) (1/4 : ℝ)).ne'
    rw [hj, add_sub_cancel_left, Real.rpow_neg (hp j).le, mul_inv_cancel_left₀ hp']

def Conclusions (u : ℝ) (ν : ℝ → Law) : Prop :=
  KernelFamily φ W u ν ∧
  (∀ {Y : Type*} [MeasurableSpace Y] {Q : ProbabilityMeasure Y}
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) (ρ : ℝ → Law),
    KernelFamily φ V u ρ → ρ = ν) ∧
  Function.Injective ν ∧
  (∀ m, SmoothWitness (ν m) ∧ Native.NonGaussian (Native.push (ν m)) ∧
    ∀ᵐ x ∂(ν m : Measure Fourier), RealSymmetric x ∧ ∀ t : ℝ, 0 < t → HasOrder t x) ∧
  (∀ (i : Cutoff) (c : ℝ), ∀ᵐ sample ∂(P : Measure Ω), ∀ k l : Grid 4,
    Native.matrix (Native.embed (kernel φ W i c sample)) k l =
      torusOperatorKernelCoeff (inverse φ W i c sample) k l) ∧
  PaperMassRecovery ν ∧
  ∀ {I : Type*} {l : Filter I} (i : I → Cutoff) (c : I → ℝ),
  Tendsto (fun j => (i j).ε) l (𝓝 0) →
  Tendsto (fun j => 2 * Real.pi ^ 2 * Real.log (1 / (i j).ε) / (i j).strength ^ 2 -
    (Real.log (1 / (i j).ε) + 21/32 * Real.log (Real.log (1 / (i j).ε)) + u)) l (𝓝 0) →
  (∀ m : ℝ, (∃ r : I → ℝ, Tendsto r l (𝓝 0) ∧
      ∀ᶠ j in l, c j = referenceMass φ W (i j) +
        Real.log (1 / (i j).ε) ^ (-(1/4 : ℝ)) * (m + r j)) →
    ∀ t : ℝ, 0 < t →
    Tendsto (fun j => orderLaw t (physicalLaw φ W (i j) (c j))) l
      (𝓝 (orderLaw t (ν m)))) ∧
  (Tendsto (fun j => |Real.log (1 / (i j).ε) ^ (1/4 : ℝ) * (c j - referenceMass φ W (i j))|) l atTop →
    ∀ δ : ℝ, 0 < δ → Tendsto (fun j => (P : Measure Ω).real
      {sample | δ ≤ ‖to94 (kernel φ W (i j) (c j) sample)‖}) l (𝓝 0))

theorem theorem_1_1 (u : ℝ) : ∃! ν : ℝ → Law, Conclusions φ W u ν := by
  obtain ⟨ν,⟨hf,hr,hi,hg,ht⟩,_⟩ := Critical.Paper.main φ W u
  refine ⟨ν,⟨hf,fun _ _ h => h.independent hf,hi,
    fun m => ⟨(smooth_iff _).mpr (hg m).1,(hg m).2,hf.support m⟩,
    Native.full_inverse φ W,hr,?_⟩,fun ρ h => h.1.independent hf⟩
  intro indexTy filt seq masses hsmall hcoupling
  have along := ht seq masses hsmall hcoupling
  exact ⟨fun m hm => along.1 m ((mass_window_iff φ W seq masses m).mpr hm),along.2⟩

#print axioms Critical.Paper.Edition.theorem_1_1
end Critical.Paper.Edition
