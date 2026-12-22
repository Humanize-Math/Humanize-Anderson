import Critical.AnnulusPowerJacket

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem cost16_bound (hs : Small s) (hk : 0 < κ) (u : UV)
    (hb : ∀ x, (∫ y, window (κ/(6*s)) x y) ≤ B*s^4)
    (hu : ∀ x, W x s κ u ≤ C) :
    cost16 s κ u^16 ≤ C^14 * (B*s^4*‖u‖^2) := by
  rw [cost16_pow]
  have hw (x) : W x s κ u ^ 16 ≤ C^14 * W x s κ u ^ 2 := by
    rw [show (16:ℕ)=14+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (W_nn x s κ u) (hu x) 14) (sq_nonneg _)
  refine (integral_mono (ci ((W_cts s κ u).pow 16))
    ((ci ((W_cts s κ u).pow 2)).const_mul _) hw).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (average_square hs hk u hb) (by positivity)

theorem cost16_smooth (hs : Small s) (hk : 0 < κ) (f : Field) (hB : 0 < B)
    (hb : ∀ x, (∫ y, window (κ/(6*s)) x y) ≤ B*s^4) :
    cost16 s κ (l2 f) ^ 16 ≤ (B*s^4)^8 * mass16 f := by
  have hp := hs.pos
  let a := κ/(6*s)
  have ha : 0 ≤ a := by unfold a; positivity
  have he (x : UnitTorus) : W x s κ (l2 f)^16 ≤ (B*s^4)^7 * weighted a x f 16 := by
    have hw := W_shell hs hk f x x
    rw [show window (κ/(6*s)) x x = 1 by simp [window],one_mul] at hw
    rw [show (16:ℕ) = 2*8 by decide,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hw 8).trans (weighted_eighth a x f (by positivity) (hb x))
  rw [cost16_pow]
  refine (integral_mono (ci ((W_cts _ _ _).pow 16))
    ((ci (weighted_cts16 a f)).const_mul _) he).trans ?_
  rw [integral_const_mul,pow_succ (B*s^4) 7,mul_assoc ((B*s^4)^7) (B*s^4)]
  exact mul_le_mul_of_nonneg_left (weighted_integral_bound16 ha f hb) (by positivity)

end Critical.Shield.Spatial.Quartic
