import PaperAlignment.PowerCost
import PaperAlignment.PowerSchur

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenJacketFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
theorem weighted_integral_boundEven (ha : 0 ≤ a) (f : Field)
    (h : ∀ x, (∫ y, window a x y) ≤ B) :
    (∫ x, weighted a x f (order eP)) ≤ B * massP (order eP) f := by
  have hh (y : UnitTorus) : (∫ x, (1:ℝ) * window a x y) ≤ B := by
    have hg (x) : (1:ℝ)*window a x y = window a y x := by rw [one_mul,window,window,dist_comm]
    simp_rw [hg]
    exact h y
  simpa only [one_mul] using weighted_leEven eP (integrable_const 1) ha f hh

theorem wages_massEven (s κ : ℝ) (u : UV) :
    massP (order eP) (wages s κ u) = costEven eP s κ u ^ (order eP) := by
  rw [massP,costEven_pow]
  simp_rw [wages_norm]

theorem jacket_surfaceEven (hs : 0 < s) (ha : 0 ≤ a)
    (hB : 0 < B) (hb : ∀ x, (∫ y, window a x y) ≤ B*s^4) (κ : ℝ) (u : UV) :
    surfaceEven eP (jacket s κ a u) ^ (order eP) ≤ (B / tax κ)^(eP+2) * costEven eP s κ u ^ (order eP) := by
  have ht := tax_pos κ
  let f := wages s κ u
  have hw (x : UnitTorus) : (jacket s κ a u x) ^ (order eP) ≤
      (B*s^4)^(eP+1)/(s^4*tax κ)^(eP+2) * weighted a x f (order eP) := by
    have hh := weighted_even eP a x f (by positivity) (hb x)
    unfold jacket
    rw [show ((order eP):ℕ) = 2*(eP+2) from rfl,pow_mul,Real.sq_sqrt
      (div_nonneg (weighted_nn _ _ _ _) (by positivity)),div_pow]
    refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
    ring
  rw [surfaceEven_pow eP (jacket_cts _ _ _ _)]
  refine (integral_mono (ci ((jacket_cts _ _ _ _).pow (order eP)))
    ((ci (weighted_ctsEven eP a f)).const_mul _) hw).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (weighted_integral_boundEven eP ha f hb)
    (by positivity : 0 ≤ (B*s^4)^(eP+1)/(s^4*tax κ)^(eP+2))).trans_eq ?_
  rw [show massP (order eP) f = costEven eP s κ u^(order eP) from wages_massEven eP _ _ _]
  rw [div_pow,mul_pow,mul_pow,pow_succ (s^4) (eP+1),pow_succ B (eP+1)]
  field_simp
  ring

theorem costEven_bound (hs : Small s) (hk : 0 < κ) (u : UV)
    (hb : ∀ x, (∫ y, window (κ/(6*s)) x y) ≤ B*s^4)
    (hu : ∀ x, W x s κ u ≤ C) :
    costEven eP s κ u^(order eP) ≤ C^(2*(eP+1)) * (B*s^4*‖u‖^2) := by
  rw [costEven_pow]
  have hw (x) : W x s κ u ^ (order eP) ≤ C^(2*(eP+1)) * W x s κ u ^ 2 := by
    rw [show ((order eP):ℕ)=(2*(eP+1))+2 by unfold order;omega,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (W_nn x s κ u) (hu x) (2*(eP+1))) (sq_nonneg _)
  refine (integral_mono (ci ((W_cts s κ u).pow (order eP)))
    ((ci ((W_cts s κ u).pow 2)).const_mul _) hw).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (average_square hs hk u hb) (by rw [pow_mul]; positivity)

theorem costEven_smooth (hs : Small s) (hk : 0 < κ) (f : Field) (hB : 0 < B)
    (hb : ∀ x, (∫ y, window (κ/(6*s)) x y) ≤ B*s^4) :
    costEven eP s κ (l2 f) ^ (order eP) ≤ (B*s^4)^(eP+2) * massP (order eP) f := by
  have hp := hs.pos
  let a := κ/(6*s)
  have ha : 0 ≤ a := by unfold a; positivity
  have he (x : UnitTorus) : W x s κ (l2 f)^(order eP) ≤ (B*s^4)^(eP+1) * weighted a x f (order eP) := by
    have hw := W_shell hs hk f x x
    rw [show window (κ/(6*s)) x x = 1 by simp [window],one_mul] at hw
    rw [show ((order eP):ℕ) = 2*(eP+2) from rfl,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hw (eP+2)).trans (weighted_even eP a x f (by positivity) (hb x))
  rw [costEven_pow]
  refine (integral_mono (ci ((W_cts _ _ _).pow (order eP)))
    ((ci (weighted_ctsEven eP a f)).const_mul _) he).trans ?_
  rw [integral_const_mul,pow_succ (B*s^4) (eP+1),mul_assoc ((B*s^4)^(eP+1)) (B*s^4)]
  exact mul_le_mul_of_nonneg_left (weighted_integral_boundEven eP ha f hb) (by positivity)

theorem bounded_dataEven (hs : Small s) (hk : 0 < κ) (u : UV) :
    costEven eP s κ u^(order eP) ≤ volumeFee κ hk * s^4 * ‖u‖^(order eP) := by
  refine (costEven_bound eP hs hk u ((window_mass hk).choose_spec.2 hs.pos)
    (fun x => W_ceiling hs hk.le x u)).trans_eq ?_
  rw [show (order eP)=(2*(eP+1))+2 by unfold order;omega,pow_add]
  unfold volumeFee
  ring

theorem free_costEven (hs : Small s) (hk : 0 < κ) (f : Field) :
    (costEven eP s κ (l2 f) / s^2)^(order eP) ≤ volumeFee κ hk ^(eP+2) * massP (order eP) f := by
  have hp := hs.pos
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact (costEven_smooth eP hs hk f (volumeFee_pos κ hk)
    ((window_mass hk).choose_spec.2 hp)).trans_eq (by rw [mul_pow,←pow_mul,←pow_mul,show 2*order eP = 4*(eP+2) by unfold order; omega];ring)

variable {w : ℝ} {u : UV}
theorem domain_feeEven (hs : Small s) (hk : 0 < κ) (hw : s ≤ w) (hu : ‖u‖ ≤ C) :
    costEven eP s κ u ^ (order eP) ≤ (volumeFee κ hk * C^(order eP))*w^4 := by
  have hp := hs.pos
  refine (bounded_dataEven eP hs hk u).trans ?_
  rw [mul_right_comm _ (s^4)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu (order eP))
    (volumeFee_pos _ hk).le) (pow_le_pow_left₀ hp.le hw 4) (by positivity)
    (mul_nonneg (volumeFee_pos _ hk).le ((order_even eP).pow_nonneg _))

theorem sumEven (x y : ℝ) : (x+y)^(order eP) ≤ 2^(order eP)*x^(order eP)+2^(order eP)*y^(order eP) := by
  rw [←show |x+y|^(order eP) = (x+y)^(order eP) by exact Even.pow_abs (order_even eP : Even ((order eP):ℕ)) _]
  rcases le_total |x| |y| with h|h
  · have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le x y).trans
      ((add_le_add h (le_refl _)).trans_eq (two_mul _).symm)) (order eP)
    rw [mul_pow,Even.pow_abs (order_even eP : Even ((order eP):ℕ)) y] at hh
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) ((order_even eP).pow_nonneg _)))
  · have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le x y).trans
      ((add_le_add (le_refl _) h).trans_eq (two_mul _).symm)) (order eP)
    rw [mul_pow,Even.pow_abs (order_even eP : Even ((order eP):ℕ)) x] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) ((order_even eP).pow_nonneg _)))

theorem abstract_surfaceEven_sum {a b x y : ℝ} (h : 0 ≤ x) (hu : x ≤ a*y+b) :
    x^(order eP) ≤ 2^(order eP)*a^(order eP)*y^(order eP)+2^(order eP)*b^(order eP) :=
  (pow_le_pow_left₀ h hu (order eP)).trans ((sumEven eP _ _).trans_eq (by rw [mul_pow]; ring))

end Critical.Shield.Spatial.Quartic


