import FixedMass.PhysicalTerminalMixedFromHistory
import FixedMass.ScreeningSupplyLaw

/-! The limiting independent white noise is realized on the product of the
original probability space with itself. The prelimit law and real inverse
are statements about the supplied white noise on its original space. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance independentCopy_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance independentCopy_nativeMeasurable : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
local instance independentCopy_nativeBorel : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩

def fixedMassIndependentCopyProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) : ProbabilityMeasure (Ω × Ω) :=
  ⟨(P : Measure Ω).prod (P : Measure Ω),inferInstance⟩

def fixedMassProductFirstWhiteNoise {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    WhiteNoiseLaw (volume : Measure UnitTorus) (fixedMassIndependentCopyProbability P : Measure (Ω × Ω)) :=
  W.pullback (whiteNoise_measurePreserving_prod_fst _ _)

def fixedMassProductIndependentWhiteNoise {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    WhiteNoiseLaw (volume : Measure UnitTorus) (fixedMassIndependentCopyProbability P : Measure (Ω × Ω)) :=
  W.pullback (whiteNoise_measurePreserving_prod_snd _ _)

theorem fixedMassProductWhiteNoise_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (f g : _) :
    IndepFun ((fixedMassProductFirstWhiteNoise P W).evaluate f)
      ((fixedMassProductIndependentWhiteNoise P W).evaluate g)
      (fixedMassIndependentCopyProbability P : Measure (Ω × Ω)) :=
  W.indepFun_evaluate_product W f g

def fixedMassCanonicalObservedNativeLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ) (ε : ℝ) :
    ProbabilityMeasure UnitTorusNativeStrongJointDistribution :=
  let R (ω : Ω) := fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)
  let hR := (measurable_fixedMassInverseVersion m hm strength ε (C ε)).comp (φ.measurable_sample W ε)
  P.map (continuous_unitTorusJointNativeStrongDistribution.measurable.comp
    (measurable_unitTorusObservedDistribution W m strength ε hm (R := R) hR)).aemeasurable

def fixedMassCanonicalIndependentLimitNativeLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) :
    ProbabilityMeasure UnitTorusNativeStrongJointDistribution :=
  let Q := fixedMassIndependentCopyProbability P
  let M := unitTorusCanonicalLawData Q m hm strength φ
    (fixedMassProductFirstWhiteNoise P W) (fixedMassProductIndependentWhiteNoise P W)
    (fixedMassProductWhiteNoise_indepFun P W)
  Q.map (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit).aemeasurable

theorem ae_fixedMassCanonical_inverse {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m strength : ℝ} (hm : 0 < m) (hStrength : 0 < strength) (C : ℝ → ℝ)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂(P : Measure Ω),
      IsDomainInverse (fixedMassOperator m strength ε (C ε) (φ.sample W ε ω))
        (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)) :=
  ae_fixedMassInverseVersion_microscopicNoise W hm hStrength hε.1 hε.2
    φ.radius_nonneg (φ.smooth.of_le (by simp)) φ.support φ.bounded φ.mass
    (φ.sample W ε) (φ.measurable_sample W ε) (φ.sample_real W ε) (φ.sample_ae W hε.1)

set_option maxHeartbeats 2600000 in
theorem fixedMassCanonicalObservedNativeLaw_pullback {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
    {π : Ξ → Ω} (hπ : MeasurePreserving π (Q : Measure Ξ) (P : Measure Ω))
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (C : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    fixedMassCanonicalObservedNativeLaw Q φ (W.pullback hπ) hm strength C ε =
      fixedMassCanonicalObservedNativeLaw P φ W hm strength C ε := by
  let V := W.pullback hπ
  let R (ω : Ω) := fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω)
  let S (p : Ξ) := fixedMassInverseVersion m hm strength ε (C ε) (φ.sample V ε p)
  let F := unitTorusObservedDistribution W m strength ε hm R
  let G := unitTorusObservedDistribution V m strength ε hm S
  have hCoord (j : ℕ) : ∀ᵐ p ∂(Q : Measure Ξ),
      unitTorusJointCoordinates (G p) j = unitTorusJointCoordinates (F (π p)) j := by
    filter_upwards [ae_unitTorusObservedDistribution_coordinate V m strength ε hm S j,
      hπ.quasiMeasurePreserving.ae (ae_unitTorusObservedDistribution_coordinate W m strength ε hm R j),
      φ.ae_sample_pullback W hπ hε] with p hp hp' hsample
    change φ.sample V ε p = φ.sample W ε (π p) at hsample
    change unitTorusJointCoordinates (unitTorusObservedDistribution V m strength ε hm S p) j =
      unitTorusJointCoordinates (unitTorusObservedDistribution W m strength ε hm R (π p)) j
    rw [hp,hp']
    change W.evaluate (unitTorusPhysicalProbe m hm j).noiseTest (π p) +
      normalizedMatrix m strength ε hm (S p) (unitTorusPhysicalProbe m hm j).test
        (unitTorusPhysicalProbe m hm j).test = _
    rw [show S p = R (π p) from congrArg (fixedMassInverseVersion m hm strength ε (C ε)) hsample]
  have hEq : G =ᵐ[(Q : Measure Ξ)] F ∘ π := by
    filter_upwards [ae_all_iff.2 hCoord] with p hp
    exact injective_unitTorusJointCoordinates (funext hp)
  have hF : Measurable (unitTorusJointNativeStrongDistribution ∘ F) :=
    continuous_unitTorusJointNativeStrongDistribution.measurable.comp
      (measurable_unitTorusObservedDistribution W m strength ε hm
        ((measurable_fixedMassInverseVersion m hm strength ε (C ε)).comp (φ.measurable_sample W ε)))
  apply ProbabilityMeasure.toMeasure_injective
  change (Q : Measure Ξ).map (unitTorusJointNativeStrongDistribution ∘ G) =
    (P : Measure Ω).map (unitTorusJointNativeStrongDistribution ∘ F)
  calc
    _ = (Q : Measure Ξ).map ((unitTorusJointNativeStrongDistribution ∘ F) ∘ π) :=
      Measure.map_congr (hEq.mono fun _ eq ↦ congrArg unitTorusJointNativeStrongDistribution eq)
    _ = _ := by rw [← Measure.map_map hF hπ.measurable,hπ.map_eq]

end FixedMass
