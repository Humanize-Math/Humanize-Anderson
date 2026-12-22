import PaperAlignment.PrefixQuadratic
import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.MicroscopicNoiseSymmetry

/-! Reflection of a general matrix kinetic symbol and of the clipped
microscopic inverse. Only simultaneous inversion of all axes is needed. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance logStartReflectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

attribute [local instance] Critical.fourier_separable

def mirrorInput (f : FieldSample) : FieldSample := f.comp ⟨Neg.neg,continuous_neg⟩

theorem reflect_green {G : KineticMatrix} (hG : matrixCube G (1/8)) (x : ℝ) :
    torusReflectOperator (green (matrixHeat G hG) (radiusTime x)) =
      green (matrixHeat G hG) (radiusTime x) := by
  unfold Mass.green RealAxis.HeatSymbol.shortGreen
  apply torusReflectOperator_fourierMultiplier
  intro k
  have he : (matrixHeat G hG).ω (-k) = (matrixHeat G hG).ω k := by
    change matrixSymbol G (-k) = matrixSymbol G k
    unfold matrixSymbol
    rw [periodicFrequency_neg_reflection]
    simp only [matrixForm,Pi.neg_apply,mul_neg,neg_mul,neg_neg]
  rw [he]

theorem mirror_mult (F : FieldSample) :
    torusMultiplication (mirrorInput F) = torusReflectOperator (torusMultiplication F) := by
  ext u : 1
  rw [torusReflectOperator_apply]
  let R := unitTorusReflectionIsometry
  apply Lp.ext
  have hNeg := measurePreserving_unitTorus_neg.quasiMeasurePreserving
  filter_upwards [torusMultiplication_coe (mirrorInput F) u,
    unitTorusReflectionIsometry_coe (torusMultiplication F (R u)),
    hNeg.ae (torusMultiplication_coe F (R u)),hNeg.ae (unitTorusReflectionIsometry_coe u)]
    with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,show R u (-z) = u (- -z) from h₄,neg_neg]
  rfl

def seedOperator (i : Cutoff) (B c : ℝ) (K : UnitTorusOperator) (f : FieldSample) :=
  effectivePotential K (initialEffectivePotential B i.strength i.ε (c-1) f)

theorem mirror_seed (i : Cutoff) (B c : ℝ) (K : UnitTorusOperator) (hK : torusReflectOperator K = K)
    (f : FieldSample) :
    seedOperator i B c K (mirrorInput f) = torusReflectOperator (seedOperator i B c K f) := by
  have hu : initialEffectivePotential B i.strength i.ε (c-1) (mirrorInput f) =
      torusReflectOperator (initialEffectivePotential B i.strength i.ε (c-1) f) := by
    unfold initialEffectivePotential
    rw [← mirror_mult]
    rfl
  unfold seedOperator
  rw [hu,← unitTorusOperatorConjugation_reflect,← unitTorusOperatorConjugation_reflect]
  exact effectivePotential_conjugation _ (by rw [unitTorusOperatorConjugation_reflect,hK]) _

theorem mirror_kernel (i : Cutoff) (B c : ℝ) (K : UnitTorusOperator)
    (hK : torusReflectOperator K = K) (f : FieldSample) {t : ℝ} (ht : 0 < t)
    (x y : UnitTorus) :
    physicalHeatSmoothedKernel ht (seedOperator i B c K (mirrorInput f)) (x,y) =
      physicalHeatSmoothedKernel ht (seedOperator i B c K f) (-x,-y) := by
  rw [mirror_seed i B c K hK]
  unfold physicalHeatSmoothedKernel
  rw [torusReflectOperator_apply,← physicalHeatVector_reflect ht x,
    ← physicalHeatVector_reflect ht y]
  exact (unitTorusReflectionIsometry.inner_map_map _ _).symm.trans (by
    rw [unitTorusReflectionIsometry_apply_twice])

end Critical.Shield.Alarm.OffBall.Source.Boot
