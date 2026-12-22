import Critical.RecordField
import FixedMass.InitialGap
import PAM4D.TorusNumericalPositivity

/-!
# Initial clipped sample on the resampled physical field

The Hamiltonian of a sample is D + V, whereas the screened operator
subtracts its effective potential. Consequently V is the negative of
the initial effective potential, also for an anisotropic principal part.
-/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory
open scoped FixedMass ContinuousMap InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem continuous_potential (B s ε C : ℝ) :
    Continuous (initialEffectivePotential B s ε C) := by
  let clip : C(ℂ, ℂ) :=
    ⟨fun z => ((max (-B/ε^2) (min (B/ε^2) (coupling s ε * z.re)) : ℝ) : ℂ),
     Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
      (continuous_const.mul Complex.continuous_re)))⟩
  have h : Continuous (clampedPotential B s ε) := ContinuousMap.continuous_postcomp clip
  exact torusMultiplicationCLM.continuous.comp (h.sub continuous_const)

def sample (B : ℝ) (i : Cutoff) (c : ℝ) (d : Modes.Kinetic) : Modes.Sample (Ω × ℝ) where
  ref := d
  V x := -initialEffectivePotential B i.strength i.ε (c-1) (Resampling.field φ W i x)
  meas u := by
    have h := (continuous_potential B i.strength i.ε (c-1)).neg
    exact (h.measurable.comp (Resampling.field_measurable φ W i)).apply_continuousLinearMap u
  symm x f g := by
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply,
      inner_neg_left, inner_neg_right]
    unfold initialEffectivePotential
    exact congrArg Neg.neg (torusMultiplication_symmetric _
      (fun z => by simp [clampedPotential]) f g).symm

theorem potential (B : ℝ) (i : Cutoff) (c : ℝ) (d : Modes.Kinetic) (x : Ω × ℝ) :
    (sample φ W B i c d).V x =
      -initialEffectivePotential B i.strength i.ε (c-1) (Resampling.field φ W i x) := rfl

theorem size {B : ℝ} (hB : 0 < B) (i : Cutoff) (c : ℝ) (d : Modes.Kinetic) (x : Ω × ℝ) :
    ‖(sample φ W B i c d).V x‖ ≤ |c-1| + B/i.ε^2 := by
  rw [potential, norm_neg, add_comm]
  exact initialEffectivePotential_norm_le hB.le _ _ _

theorem agrees {B : ℝ} (i : Cutoff) (c : ℝ) (d : Modes.Kinetic) (x : Ω × ℝ)
    (hx : clampedPotential B i.strength i.ε (Resampling.field φ W i x) =
      rawPotential i.strength i.ε (Resampling.field φ W i x)) :
    (sample φ W B i c d).V x =
      fixedMassPerturbation i.strength i.ε (c-1) (Resampling.field φ W i x) := by
  let r := Resampling.field φ W i x
  have hr (z : UnitTorus) : (r z).im = 0 := by
    simp [r, Resampling.field, residual, φ.sample_real W i.ε x.1 z]
  have hraw : rawPotential i.strength i.ε r = (coupling i.strength i.ε : ℂ) • r := by
    ext z
    change ((coupling i.strength i.ε * (r z).re : ℝ) : ℂ) =
      (coupling i.strength i.ε : ℂ) * r z
    rw [Complex.ofReal_mul]
    congr 1
    apply Complex.ext <;> simp [hr z]
  rw [potential, initialEffectivePotential, hx, hraw]
  change -(torusMultiplicationCLM ((coupling i.strength i.ε : ℂ) • r -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ))) = _
  rw [map_sub, map_smul, torusMultiplicationCLM_apply, torusMultiplicationCLM_apply,
    torusMultiplication_const, neg_sub, fixedMassPerturbation, torusScaledNoiseOperator,
    torusMultiplicationCLM_apply]
  rfl

end Critical.Seed
