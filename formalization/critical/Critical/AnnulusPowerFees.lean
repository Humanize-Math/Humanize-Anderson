import Critical.AnnulusPowerMotion

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highFeesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem bounded_data16 (hs : Small s) (hk : 0 < κ) (u : UV) :
    cost16 s κ u^16 ≤ volumeFee κ hk * s^4 * ‖u‖^16 := by
  refine (cost16_bound hs hk u ((window_mass hk).choose_spec.2 hs.pos)
    (fun x => W_ceiling hs hk.le x u)).trans_eq ?_
  unfold volumeFee
  ring

theorem free_cost16 (hs : Small s) (hk : 0 < κ) (f : Field) :
    (cost16 s κ (l2 f) / s^2)^16 ≤ volumeFee κ hk ^8 * mass16 f := by
  have hp := hs.pos
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact (cost16_smooth hs hk f (volumeFee_pos κ hk)
    ((window_mass hk).choose_spec.2 hp)).trans_eq (by ring)

variable {w : ℝ} {u : UV}
theorem domain_fee16 (hs : Small s) (hk : 0 < κ) (hw : s ≤ w) (hu : ‖u‖ ≤ C) :
    cost16 s κ u ^ 16 ≤ (volumeFee κ hk * C^16)*w^4 := by
  have hp := hs.pos
  refine (bounded_data16 hs hk u).trans ?_
  rw [mul_right_comm _ (s^4)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 16)
    (volumeFee_pos _ hk).le) (pow_le_pow_left₀ hp.le hw 4) (by positivity)
    (mul_nonneg (volumeFee_pos _ hk).le (by positivity))

theorem sum_sixteenth (x y : ℝ) : (x+y)^16 ≤ 65536*x^16+65536*y^16 := by
  rw [←show |x+y|^16 = (x+y)^16 by exact Even.pow_abs (⟨8,rfl⟩ : Even (16:ℕ)) _]
  rcases le_total |x| |y| with h|h
  · have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le x y).trans
      ((add_le_add h (le_refl _)).trans_eq (two_mul _).symm)) 16
    rw [mul_pow,Even.pow_abs (⟨8,rfl⟩ : Even (16:ℕ)) y] at hh
    linarith only [hh,show 0 ≤ x^16 by positivity]
  · have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le x y).trans
      ((add_le_add (le_refl _) h).trans_eq (two_mul _).symm)) 16
    rw [mul_pow,Even.pow_abs (⟨8,rfl⟩ : Even (16:ℕ)) x] at hh
    linarith only [hh,show 0 ≤ y^16 by positivity]

theorem abstract_sixteen_sum {a b x y : ℝ} (h : 0 ≤ x) (hu : x ≤ a*y+b) :
    x^16 ≤ 65536*a^16*y^16+65536*b^16 :=
  (pow_le_pow_left₀ h hu 16).trans ((sum_sixteenth _ _).trans_eq (by ring))

end Critical.Shield.Spatial.Quartic
