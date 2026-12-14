import FixedMass.RegionalGaussianResampling
import FixedMass.RegionalIndependentFamilies

/-! A measurable inside/outside representation of the complete
microscopic Gaussian sample, using countable dense probes. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

private def denseMicroscopicProbe (u : C(UnitTorus, ℂ)) (i : ℕ) : ℂ :=
  u (TopologicalSpace.denseSeq UnitTorus i)

private theorem denseMicroscopicProbe_measurableEmbedding : MeasurableEmbedding denseMicroscopicProbe := by
  have hMeas : Measurable denseMicroscopicProbe :=
    measurable_pi_lambda _ fun i ↦
      (ContinuousMap.evalCLM ℂ (TopologicalSpace.denseSeq UnitTorus i)).continuous.measurable
  have hInj : Injective denseMicroscopicProbe := fun f g h ↦
    ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
      f.continuous g.continuous h)
  exact hMeas.measurableEmbedding hInj

private theorem exists_microscopicSampleFromProbes :
    ∃ G : (ℕ → ℂ) → C(UnitTorus, ℂ), Measurable G ∧ G ∘ denseMicroscopicProbe = id :=
  denseMicroscopicProbe_measurableEmbedding.exists_measurable_extend
    (g := id) measurable_id (fun _ ↦ ⟨(0 : C(UnitTorus, ℂ))⟩)

/-- Every continuous microscopic sample is reconstructed from its dense
coordinate evaluations, by a map defined on all sequences. -/
def microscopicSampleFromProbes : (ℕ → ℂ) → C(UnitTorus, ℂ) :=
  Classical.choose exists_microscopicSampleFromProbes

theorem measurable_microscopicSampleFromProbes : Measurable microscopicSampleFromProbes :=
  (Classical.choose_spec exists_microscopicSampleFromProbes).1

theorem microscopicSampleFromProbes_dense (u : C(UnitTorus, ℂ)) :
    microscopicSampleFromProbes (denseMicroscopicProbe u) = u :=
  congrFun (Classical.choose_spec exists_microscopicSampleFromProbes).2 u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Dense microscopic test family restricted to a Borel input region. -/
def UnitTorusMollifier.regionalProbeTest (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε)
    (A : Set UnitTorus) (hA : MeasurableSet A) (i : ℕ) : RealTorusL2 :=
  whiteNoiseRegionalTest A hA (φ.test hε (TopologicalSpace.denseSeq UnitTorus i))

theorem UnitTorusMollifier.regionalProbeTest_zero_outside (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (A : Set UnitTorus) (hA : MeasurableSet A) (i : ℕ) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ A → φ.regionalProbeTest hε A hA i y = 0 := by
  filter_upwards [whiteNoiseRegionalTest_coe A hA (φ.test hε (TopologicalSpace.denseSeq UnitTorus i))]
    with y hy hOut
  exact hy.trans (indicator_of_not_mem hOut _)

def UnitTorusMollifier.regionalGaussianInput (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (A : Set UnitTorus) (hA : MeasurableSet A) (ω : Ω) (i : ℕ) : ℝ :=
  W.evaluate (φ.regionalProbeTest hε A hA i) ω

omit [IsProbabilityMeasure P] in
theorem UnitTorusMollifier.measurable_regionalGaussianInput (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (A : Set UnitTorus) (hA : MeasurableSet A) :
    Measurable (φ.regionalGaussianInput W hε A hA) :=
  measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (φ.regionalProbeTest hε A hA i)

omit [IsProbabilityMeasure P] in
/-- Reconstruct the original sample by adding corresponding regional
probes. The equality is simultaneous in all spatial evaluations. -/
theorem UnitTorusMollifier.sample_eq_of_regionalGaussianInputs (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (A : Set UnitTorus) (hA : MeasurableSet A) :
    φ.sample W ε =ᵐ[P] fun ω ↦ microscopicSampleFromProbes
      (fun i ↦ ((φ.regionalGaussianInput W hε A hA ω i +
        φ.regionalGaussianInput W hε Aᶜ hA.compl ω i : ℝ) : ℂ)) := by
  let d := TopologicalSpace.denseSeq UnitTorus
  have hEval (i : ℕ) :
      (fun ω ↦ φ.sample W ε ω (d i)) =ᵐ[P] fun ω ↦
        ((φ.regionalGaussianInput W hε A hA ω i +
          φ.regionalGaussianInput W hε Aᶜ hA.compl ω i : ℝ) : ℂ) := by
    let f := φ.regionalProbeTest hε A hA i
    let g := φ.regionalProbeTest hε Aᶜ hA.compl i
    have hSum : f + g = φ.test hε (d i) := whiteNoiseRegionalTest_add_compl _ _ _
    have hMap := W.linearIsometry_coeFn (f + g)
    rw [map_add] at hMap
    filter_upwards [φ.sample_ae W hε (d i),hMap,Lp.coeFn_add (W.linearIsometry f) (W.linearIsometry g),
      W.linearIsometry_coeFn f,W.linearIsometry_coeFn g] with ω h₁ h₂ h₃ h₄ h₅
    change φ.sample W ε ω (d i) = (W.evaluate (φ.test hε (d i)) ω : ℂ) at h₁
    rw [← hSum, ← h₂, h₃, Pi.add_apply, h₄, h₅] at h₁
    exact h₁
  filter_upwards [ae_all_iff.2 hEval] with ω hω
  have hEq : denseMicroscopicProbe (φ.sample W ε ω) =
      fun i ↦ ((φ.regionalGaussianInput W hε A hA ω i +
        φ.regionalGaussianInput W hε Aᶜ hA.compl ω i : ℝ) : ℂ) := funext hω
  rw [← hEq,microscopicSampleFromProbes_dense]

/-- Regional Gaussian probes and the candidate data at each radius
form two independent complete inside/outside inputs. -/
theorem indepFun_microscopicAndMarked_inside_outside
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (A : Set UnitTorus) (hA : MeasurableSet A)
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) :
    IndepFun
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦
        (φ.regionalGaussianInput W hε A hA p.1,
          fun i ↦ restrictCandidates (C i ×ˢ univ) (p.2 i)))
      (fun p : Ω × (Fin n → UnitTorusCandidate) ↦
        (φ.regionalGaussianInput W hε Aᶜ hA.compl p.1,
          fun i ↦ restrictCandidates ((C i)ᶜ ×ˢ univ) (p.2 i)))
      (physicalScreeningProductLaw P L q) :=
  whiteNoise_markedCandidateSchedule_disjoint_regions W disjoint_compl_right
    (φ.regionalProbeTest hε A hA) (φ.regionalProbeTest hε Aᶜ hA.compl)
    (φ.regionalProbeTest_zero_outside hε A hA) (φ.regionalProbeTest_zero_outside hε Aᶜ hA.compl)
    L q C (fun i ↦ (C i)ᶜ) hC (fun i ↦ (hC i).compl) (fun _ ↦ disjoint_compl_right)

end FixedMass
