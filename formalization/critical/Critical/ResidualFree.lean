import Critical.ResidualWave
import Critical.ResidualSum
import Critical.ModulationGreen
import Critical.BornDefect

/-! The Green multiplier in heat units is a contraction. This
normalization is used on both sides of the resolvent identity. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsFreeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory
variable {Q : KineticMatrix}

def normalized : Op := (y.S:ℂ)⁻¹ • y.a.shortGreen y.s

theorem contract (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h) :
    Translated (normalized y) 0 (fun j => y.S⁻¹ * greenAt Q y.S j) ∧
    ‖normalized y‖ ≤ 1 := by
  have ht := y.positive
  have hf : Translated (normalized y) 0 (fun j => y.S⁻¹ * greenAt Q y.S j) := by
    intro u j
    rw [normalized,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
      translated_short y h hy u j,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]
  refine ⟨hf,hf.norm zero_le_one (fun j => ?_)⟩
  have hj : 0 < matrixSymbol Q j := (matrixHeat Q h).pos j
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht),greenAt,abs_of_pos (cutoffGreenSymbol_pos ht hj)]
  exact (inv_mul_le_iff₀ ht).mpr (by rw [mul_one]; exact cutoffGreenSymbol_le_time hj)

def wave (γ : ℝ) (f : H) (z : Ω) : H :=
  y.a.shortGreen y.s (freeNoise φ W i γ z f)
def lifted (γ : ℝ) (f : H) (z : Ω) : H :=
  trial (y.a.shortGreen y.s) (freeNoise φ W i γ z) f

theorem normalized_eq (γ : ℝ) (f : H) (z : Ω) :
    normalized y (source φ W i y.S γ z f) = wave φ W i y γ f z := by
  have hp : (y.S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr y.positive.ne'
  rw [normalized,source,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    map_smul,inv_smul_smul₀ hp,wave]

theorem wave_meas (γ : ℝ) (f : H) : Measurable (wave φ W i y γ f) :=
  (y.a.shortGreen y.s).continuous.measurable.comp (free_meas φ W i γ f)

theorem lifted_meas (γ : ℝ) (f : H) : Measurable (lifted φ W i y γ f) :=
  (measurable_const (a := f)).add (wave_meas φ W i y γ f)

structure Free (γ A V : ℝ) : Prop where
  pos : 0 ≤ A
  small : A ≤ 1
  cost : 0 ≤ V
  symbol : ∃ w, Translated (normalized y) 0 w
  norm : ‖normalized y‖ ≤ 1
  raw : Covered P (source φ W i y.S γ) (V*A)

end Residual

end Critical.Trajectory.FirstContact.Outer
