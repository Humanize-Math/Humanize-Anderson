import Critical.AnnulusPowerSchur

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highWeightedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
theorem weighted_double (a : ℝ) (x : UnitTorus) (f : Field) (n : ℕ)
    (hB : 0 < B) (hb : (∫ z, window a x z) ≤ B) :
    (weighted a x f n)^2 ≤ B * weighted a x f (n*2) := by
  let b := weighted a x f n
  have hw : Continuous (window a x) := by unfold window; fun_prop
  have h : ∀ z, (2*B*b)*(window a x z*‖f z‖^n) ≤
      b^2 * window a x z + B^2 * (window a x z*‖f z‖^(n*2)) := by
    intro z
    rw [pow_mul]
    linarith only [mul_nonneg (window_nn a x z) (sq_nonneg (b - B*‖f z‖^n))]
  have hh := integral_mono (μ := ν) (ci (by fun_prop)) (ci (by fun_prop)) h
  rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul,
    integral_const_mul,integral_const_mul] at hh
  change 2*B*b*b ≤ b^2 * (∫ z, window a x z) + B^2 * weighted a x f (n*2) at hh
  refine le_of_mul_le_mul_left ?_ hB
  change B * b^2 ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_left hb (sq_nonneg b)]

theorem weighted_eighth (a : ℝ) (x : UnitTorus) (f : Field)
    (hB : 0 < B) (hb : (∫ z, window a x z) ≤ B) :
    (weighted a x f 2)^8 ≤ B^7 * weighted a x f 16 := by
  have he (k n : ℕ) (h : (weighted a x f 2)^k ≤ B^(k-1)*weighted a x f n)
      (hk : 1 ≤ k) :
      (weighted a x f 2)^(k*2) ≤ B^(k*2-1)*weighted a x f (n*2) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (weighted_nn _ _ _ _) _) h 2).trans ?_
    rw [mul_pow,←pow_mul]
    refine (mul_le_mul_of_nonneg_left (weighted_double a x f n hB hb)
      (pow_nonneg hB.le _)).trans_eq ?_
    rw [←mul_assoc,←pow_succ,show (k-1)*2+1=k*2-1 by omega]
  exact he 4 8 (he 2 4 (by simpa using weighted_sq a x f hB hb) (by decide)) (by decide)

end Critical.Shield.Spatial.Quartic
