import Critical.BornFull
import Critical.BornConstant
import Critical.BornMean

/-! Testing the sum of clipping and active insertions. Their
spatial density is measured before applying the random trial. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornTestedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def discrepancy (g c : ℝ) (z : Ω) : UnitTorusOperator :=
  (y.S:ℂ) • (y.bare z-freeNoise φ W i g z+massDrift c)

theorem wave_repr (h : matrixCube Q (1/8)) (ht : 0 < τ) (g : ℝ) (z : Ω) :
    (torusOperatorFourierBasis 1).repr (wave φ W i h τ g z) k =
      (g:ℂ)*((greenAt Q τ k : ℂ)*ξ φ W i k z) := by
  have he : wave φ W i h τ g z = (g:ℂ) • response φ W i h τ 0 z := by
    rw [wave,freeNoise,ContinuousLinearMap.smul_apply,map_smul]
    rfl
  rw [he,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,response_repr φ W i k h ht,sub_zero]

theorem wave_measure (h : matrixCube Q (1/8)) (τ g : ℝ) :
    Measurable (wave φ W i h τ g) := by
  have hc : Continuous (fun f : FieldSample => Shield.Alarm.Mass.green (matrixHeat Q h) τ
      ((g:ℂ) • torusMultiplication f oneMode)) := by
    have hh : Continuous (fun f : FieldSample => torusMultiplication f) :=
      torusMultiplicationCLM.continuous
    exact (Shield.Alarm.Mass.green (matrixHeat Q h) τ).continuous.comp
      (continuous_const.smul (hh.clm_apply continuous_const))
  exact hc.measurable.comp (φ.measurable_sample W i.ε)

theorem density_test {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator} (g : ℝ)
    (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2) (hd : Density.Small P D a)
    (ht : Density.Bounds D T) :
    Stay.Second μ (fun z => T z (trial (y.a.shortGreen y.s) (freeNoise φ W i g z) oneMode))
      (2*a+2*(3*a*(energyPrice φ * amplitudeSq i y.S g))) := by
  let V := wave φ W i h y.S g
  have h₁ := hd.constant ht
  have h₂ : Stay.Second μ (fun z => T z (V z)) (3*a*(energyPrice φ*amplitudeSq i y.S g)) := by
    refine hd.response (W := W) ht ?_ ?_ (wave_energy φ W i h y.positive hi g).1
    · intro j
      unfold V
      simp_rw [wave_repr φ W i j h y.positive]
      exact ((mode_test φ W i j).mul _).mul _
    · intro j
      unfold V
      simp_rw [wave_repr φ W i j h y.positive]
      exact measurable_const.mul (measurable_const.mul (ξ_measurable φ W i j))
  have he : (fun z => T z (trial (y.a.shortGreen y.s) (freeNoise φ W i g z) oneMode)) = fun z => T z (oneMode + V z) := by
    have hh : Shield.Alarm.Mass.green (matrixHeat Q h) y.S = y.a.shortGreen y.s := by
      rw [← hy,Shield.Alarm.Mass.green,Contact.S,RealAxis.HeatSymbol.time,
        Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]
    funext z
    unfold V wave
    rw [hh]
    rfl
  rw [he]
  refine h₁.combine h₂ (by norm_num) (by norm_num)
    (measurable_operator_apply_random T ht.meas
      ((continuous_const.add continuous_id).measurable.comp (wave_measure φ W i h y.S g))) ?_
  filter_upwards with z
  rw [map_add]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (T z oneMode) (T z (V z))) 2
  change _ ≤ 2*‖T z oneMode‖^2+2*‖T z (V z)‖^2
  linarith only [hh,sq_nonneg (‖T z oneMode‖-‖T z (V z)‖)]

theorem insertion_test {D : UnitTorus → Ω → ℝ} (g c : ℝ)
    (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2) (hd : Density.Small P D a)
    (ht : Density.Bounds D (discrepancy φ W i y g c)) :
    Stay.Second μ (insertionWave φ W i y g c)
      (2*a+2*(3*a*(energyPrice φ * amplitudeSq i y.S g))) := by
  exact density_test φ W i y g h hy hi hd ht

end Critical.Trajectory.FirstContact.Outer
