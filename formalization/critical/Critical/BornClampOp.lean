import Critical.BornClamp
import Critical.BornContact

/-! Identification of the multiplication operator representing the
zeroth layer after subtraction of the free noise and the mass. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornClampOpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
namespace Density

def clipOperator (B τ : ℝ) (z : Ω) : UnitTorusOperator :=
  (τ:ℂ) • torusMultiplication (clipDiff i B (φ.sample W i.ε z))

theorem clip_bounds (B τ : ℝ) :
    Bounds (clipWeight φ W i B τ) (clipOperator φ W i B τ) := by
  constructor
  · intro f
    have hc : Continuous (clipDiff i B) :=
      (OffBall.Source.Boot.clamp_cont i B).sub (OffBall.Source.Boot.raw_cont i)
    have hd : Continuous (fun u : FieldSample => (τ:ℂ) • torusMultiplication (clipDiff i B u) f) :=
      continuous_const.smul ((torusMultiplicationCLM.continuous.comp hc).clm_apply continuous_const)
    exact hd.measurable.comp (φ.measurable_sample W i.ε)
  · intro z f
    let V := clipDiff i B (φ.sample W i.ε z)
    change ‖(τ:ℂ) • torusMultiplication V f‖^2 ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      ← complexL2_integral_norm_sq,← integral_const_mul]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [torusMultiplication_coe V f] with x hx
    change τ^2*‖torusMultiplication V f x‖^2 = (τ*‖V x‖)^2*‖f x‖^2
    rw [hx,norm_mul,mul_pow,mul_pow,mul_assoc]

theorem clip_subtract (B c τ : ℝ) (z : Ω) :
    (τ:ℂ) • (initialEffectivePotential B i.strength i.ε (c-1) (φ.sample W i.ε z) -
      freeNoise φ W i (coupling i.strength i.ε) z + massDrift c) =
        clipOperator φ W i B τ z := by
  have he (f g : FieldSample) :
      torusMultiplication (f-g) = torusMultiplication f - torusMultiplication g :=
    map_sub torusMultiplicationCLM f g
  have hf : torusMultiplication (rawPotential i.strength i.ε (φ.sample W i.ε z)) =
      freeNoise φ W i (coupling i.strength i.ε) z := by
    rw [φ.rawPotential_sample_eq_smul W i.strength i.ε z]
    exact map_smul torusMultiplicationCLM _ _
  rw [clipOperator,initialEffectivePotential,clipDiff,he,he,hf,torusMultiplication_const]
  change (τ:ℂ) • (_ - massDrift c - _ + massDrift c) = _
  congr 1
  abel

end Density
end Critical.Trajectory.FirstContact.Outer
