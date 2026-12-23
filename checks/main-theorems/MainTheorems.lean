import FixedMass.PhysicalFixedMassV9Uniform
import FixedMass.PhysicalFixedMassNativeNoiseTest
import FixedMass.PhysicalFixedMassIndependentObservable
import PaperAlignment.ShapeIntroduction
import PaperAlignment.RealFiniteClosed
import Lean.Util.CollectAxioms

/-! Independent client of Humanize-Anderson commit 9e92f000.
The propositions below use the public declarations and spell out their
mathematical consequences. No changes to the upstream files are needed. -/

noncomputable section
namespace MainTheoremReview
open PAM4D FixedMass MeasureTheory Filter Topology Set ProbabilityTheory
open scoped FixedMass NNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

/-- Part I. The same deterministic C works for all realizations.
The tensor identity is checked for both the observed and the limiting laws. -/
theorem partI (φ : UnitTorusMollifier) {m a : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hc : a < Real.sqrt 2 * Real.pi) :
    ∃ C : ℝ → ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)),
      (∀ ε ∈ Ioo (0:ℝ) 1, ∀ᵐ ω ∂(P : Measure Ω),
        IsDomainInverse (fixedMassOperator m a ε (C ε) (φ.sample W ε ω))
          (fixedMassInverseVersion m hm a ε (C ε) (φ.sample W ε ω))) ∧
      Tendsto (fixedMassCanonicalObservedNativeLaw P φ W hm a C) (𝓝[>] (0:ℝ))
        (𝓝 (fixedMassCanonicalIndependentLimitNativeLaw P φ W hm a)) ∧
      ∀ F K : UnitTorusNativeTestSpace,
      (∀ ε ∈ Ioo (0:ℝ) 1,
        ((fun ω ↦ (fixedMassCanonicalObservedNative φ W hm a C ε ω).1 F)
          =ᵐ[(P : Measure Ω)] W.evaluate (unitTorusNativeNoiseTest F)) ∧
        ((fun ω ↦ (fixedMassCanonicalObservedNative φ W hm a C ε ω).2
          (unitTorusNativeKernelTensor F K)) =ᵐ[(P : Measure Ω)]
          (fun ω ↦ normalizedMatrix m a ε hm
            (fixedMassInverseVersion m hm a ε (C ε) (φ.sample W ε ω))
            (torusInitialDataL2 F.value) (torusInitialDataL2 K.value)))) ∧
      ((fun p ↦ (fixedMassCanonicalIndependentLimitNative P W hm a p).1 F)
        =ᵐ[(P : Measure Ω).prod (P : Measure Ω)]
        (fun p ↦ W.evaluate (unitTorusNativeNoiseTest F) p.1)) ∧
      (⇑(unitTorusNativeGreenProduct m F K) =ᵐ[(volume : Measure UnitTorus)]
        (fun x ↦ (bareGreen m hm (torusInitialDataL2 F.value) x).re *
          (bareGreen m hm (torusInitialDataL2 K.value) x).re)) ∧
      (let b := Real.sqrt (Real.sqrt (1 - a^2 / (Real.sqrt 2 * Real.pi)^2))
       let q := unitTorusNativeGreenProduct m F K
       (fun p ↦ (fixedMassCanonicalIndependentLimitNative P W hm a p).2
          (unitTorusNativeKernelTensor F K)) =ᵐ[(P : Measure Ω).prod (P : Measure Ω)]
          (fun p ↦ b⁻¹^2 * (b * W.evaluate q p.1 + Real.sqrt (1-b^2) * W.evaluate q p.2))) := by
  obtain ⟨C,hC⟩ := fixed_mass_v9_uniform φ hm ha hc
  refine ⟨C, ?_⟩
  intro Ω _ P W
  obtain ⟨_,hi,hl⟩ := hC P W
  refine ⟨hi,hl,fun F K => ⟨fun ε hε => ⟨?_,?_⟩,?_,?_,?_⟩⟩
  · exact ae_fixedMassCanonicalObservedNative_noise φ W hm a C ε F
  · exact ae_fixedMassCanonicalObservedNative_tensor φ W hm ha hε C F K
  · exact ae_fixedMassCanonicalIndependentLimitNative_noise P W hm a F
  · exact ae_unitTorusNativeGreenProduct m hm F K
  · exact ae_fixedMassCanonicalIndependentLimitNative_tensor P W hm ha hc F K

open Critical
open scoped Critical.Native
attribute [local instance] Critical.fourier_separable

variable (φ : UnitTorusMollifier) {Ω : Type*} [MeasurableSpace Ω]
  {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- Part II. One common law per mass. In particular the escape clause
has no finite-mass hypothesis. The smooth test is a genuine tensor. -/
theorem partII (u : ℝ) :
    ∃ ν : ℝ → Law,
    (∀ {Y : Type*} [MeasurableSpace Y] {Q : ProbabilityMeasure Y}
      (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) (ρ : ℝ → Law),
      KernelFamily φ V u ρ → ρ = ν) ∧
    Function.Injective ν ∧
    (∀ m, (∀ᵐ x ∂(ν m : Measure Fourier), RealSymmetric x ∧ ∀ t : ℝ, 0 < t → HasOrder t x) ∧
      ∃ F : UnitTorusNativeTestSpace, ∀ (b : ℝ) (v : ℝ≥0),
       (Native.push (ν m) : Measure Native.Space).map
         (fun d => d (Native.tensor F F)) ≠ gaussianReal b v) ∧
    (∀ i : Cutoff, 0 < ∫ x, weight (score ∘ physicalLaw φ W i) x) ∧
    (∀ (i : Cutoff) (c : ℝ), ∀ᵐ ω ∂(P : Measure Ω), ∀ t : ℝ, 0 < t → ∀ k : Mode,
      orderSample t (kernel φ W i c ω) k =
        (factor t k : ℂ) * torusOperatorKernelCoeff (inverse φ W i c ω) k.1 k.2) ∧
    ∀ {I : Type*} {l : Filter I} (i : I → Cutoff) (c : I → ℝ),
      Tendsto (fun j => (i j).ε) l (𝓝 0) →
      Tendsto (fun j => 2 * Real.pi ^ 2 * Real.log (1 / (i j).ε) / (i j).strength ^ 2 -
        (Real.log (1 / (i j).ε) + 21/32 * Real.log (Real.log (1 / (i j).ε)) + u)) l (𝓝 0) →
      (∀ (m : ℝ) (r : I → ℝ), Tendsto r l (𝓝 0) →
        (∀ᶠ j in l, c j = referenceMass φ W (i j) +
         Real.log (1 / (i j).ε) ^ (-(1/4 : ℝ)) * (m + r j)) →
        ∀ t : ℝ, 0 < t → Tendsto (fun j => orderLaw t (physicalLaw φ W (i j) (c j))) l
          (𝓝 (orderLaw t (ν m)))) ∧
      (Tendsto (fun j => |Real.log (1 / (i j).ε) ^ (1/4 : ℝ) *
          (c j - referenceMass φ W (i j))|) l atTop →
        ∀ δ : ℝ, 0 < δ → Tendsto (fun j => (P : Measure Ω).real
          {ω | δ ≤ ‖to94 (kernel φ W (i j) (c j) ω)‖}) l (𝓝 0)) := by
  obtain ⟨ν,⟨hf,hu,hi,hg,_,_,ht⟩,_⟩ := Paper.Edition.theorem_1_1 φ W u
  refine ⟨ν,hu,hi,fun m => ⟨(hg m).2.2,(hg m).2.1⟩,
    fun i => (hf.finiteCenter i).2.2,orderSample_physical φ W,?_⟩
  intro I l i c he hy
  obtain ⟨hw,hd⟩ := ht i c he hy
  exact ⟨fun m r hr hc => hw m ⟨r,hr,hc⟩,hd⟩

/-- The earlier public version used the corrected coordinate θ.
The same reference law works for every shape and noise realization. -/
theorem previousPartII (ψ : UnitTorusMollifier)
    {Y : Type*} [MeasurableSpace Y] {Q : ProbabilityMeasure Y}
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (θ m θ' m' : ℝ) :
    Paper.Edition.Conclusions φ W (θ - Shape.correction φ) (Shape.criticalLaw ψ V θ) ∧
    (Shape.criticalLaw φ W θ m = Shape.criticalLaw ψ V θ' m' ↔ θ = θ' ∧ m = m') ∧
    ((θ,m) ≠ (θ',m') → (Shape.criticalLaw φ W θ m : Measure Fourier) ⟂ₘ
                             (Shape.criticalLaw ψ V θ' m' : Measure Fourier)) := by
  obtain ⟨he,_,hs⟩ := Shape.introduction ψ V φ W
  refine ⟨(hs θ).1,?_⟩
  rw [he]
  have h := (Shape.universality V ψ).2.2 ψ ψ θ m θ' m'
  exact ⟨h.1,h.2.1⟩

#print axioms partI
#print axioms partII
#print axioms previousPartII
end MainTheoremReview
