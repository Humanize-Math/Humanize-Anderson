import PaperAlignment.CommonPowerTest

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerFourierTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerFourierTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



local notation "Vec" => (UnitTorus → UnitTorusL2)
variable {s : ℝ} {hs : 0 < s}

theorem torus_symbol (t : ℝ) (k : Grid 4) :
    torusHeatSymbol 1 t k = (Real.exp (-t*frequency k):ℂ) := by
  rw [torusHeatSymbol,Complex.ofReal_exp]
  change Complex.exp _ = Complex.exp (↑(-t*squareSum (periodicFrequency 1 k)))
  push_cast
  rw [neg_mul]

theorem multiplier_energy {U : UnitTorusOperator} {σ : ℝ} (hσ : 0 < σ)
    (a : Grid 4 → ℂ) (hC : 0 ≤ C)
    (h : ∀ k, ‖a k‖ ≤ C*Real.exp (-σ*frequency k))
    (hf : ∀ f k, (torusOperatorFourierBasis 1).repr (U f) k = a k * (torusOperatorFourierBasis 1).repr f k) (f : UnitTorusL2) :
    ‖U f‖ ≤ C * ‖torusFourierHeat σ hσ.le f‖ := by
  let d (k : Grid 4) := a k / (Real.exp (-σ*frequency k):ℂ)
  have hd (k) : ‖d k‖ ≤ C := by
    unfold d
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      div_le_iff₀ (Real.exp_pos _)]
    exact h k
  let D : UnitTorusOperator := torusFourierMultiplier d hC hd
  have he : U f = D (torusFourierHeat σ hσ.le f) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold D d
    rw [hf,torusFourierMultiplier_repr,torusFourierHeat_repr,torus_symbol,
      ←mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  rw [he]
  exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (torusFourierMultiplier_norm_le _ _ _) (norm_nonneg _))

def fullLeg (y : Contact (Space Ω) β) := leg y.a zero_lt_one le_rfl y.positive

def plain (y : Contact (Space Ω) β) (x : UnitTorus) := y.a.shortGreen y.s (fullLeg y x)

theorem leg_cont (y : Contact (Space Ω) β) : Continuous (fullLeg y) := by
  unfold fullLeg MatrixSmoothing.leg
  exact continuous_const.smul ((reserve _ _ _ _).continuous.comp (continuous_physicalHeatVector _))

theorem plain_bound (y : Contact (Space Ω) β) {G : KineticMatrix} (hG : matrixCube G (1/8)) (ha : y.a.ω = matrixSymbol G) (hs : 0 < y.S/16) :
    ProbeBound (plain y) hs 1 := by
  refine ⟨(y.a.shortGreen _).continuous.comp (leg_cont y),fun z => ?_⟩
  rw [trial_eq (plain y) z (operated y zero_lt_one le_rfl z) (operated_heat zero_lt_one le_rfl y z),trial_heat,one_pow,one_mul]
  apply pow_le_pow_left₀ (norm_nonneg _)
  let a (k : Grid 4) : ℂ := ↑(Real.exp (-(1*y.S)*(y.a.ω k-1)))
  have hh (k : Grid 4) : ‖a k‖ ≤ 1*Real.exp (-(y.S/16)*frequency k) := by
    unfold a
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,one_mul,one_mul,Real.exp_le_exp]
    have hl := (abs_le.mp (hG.bound (by norm_num) k)).1
    rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hl
    rw [ha]
    linarith only [mul_le_mul_of_nonneg_left hl y.positive.le, mul_nonneg y.positive.le (frequency_nn k)]
  simpa only [one_mul] using multiplier_energy (U := operated y zero_lt_one le_rfl) hs a zero_le_one hh
    (operated_symbol zero_lt_one le_rfl y) z

end Comparison
end Critical.Shield.Reset
