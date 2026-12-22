import Critical.SpatialRestartFourthJacket

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


variable {u : UV}

theorem amp_cut (hs : Small s) (hk : 0 < κ) (x y : UnitTorus) :
    amp s κ x y ^ 2 ≤ window (κ/(6*s)) y x := by
  have hp := hs.pos
  have hh : 3*(κ/(6*s)*s) ≤ κ := by
    have he : 3*(κ/(6*s)*s) = κ/2 := by field_simp; ring
    rw [he]; linarith
  rw [window,dist_comm]
  exact (pow_le_of_le_one (amp_nn s κ x y) (amp_small hs hk.le x y) (by decide : (2:ℕ) ≠ 0)).trans
    (amp_dom hs hk.le hh x y)

theorem average_square (hs : Small s) (hk : 0 < κ) (u : UV)
    (hb : ∀ x, (∫ y, window (κ/(6*s)) x y) ≤ B*s^4) :
    (∫ x, W x s κ u^2) ≤ B*s^4*‖u‖^2 := by
  let k (x y : UnitTorus) := amp s κ x y ^ 2 * ‖u y‖^2
  have hi : Integrable (Function.uncurry k) ((ν).prod ν) := by
    refine ((integrable_const (1:ℝ)).mul_prod (square_integrable u)).mono' ?_ ?_
    · exact ((amp_cts s κ).pow 2).aestronglyMeasurable.mul (square_integrable u).1.snd
    filter_upwards with p
    simp only [Function.uncurry,k,norm_mul,Real.norm_of_nonneg (sq_nonneg _),one_mul]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (amp_nn _ _ _ _) (amp_small hs hk.le _ _))
  simp_rw [W2]
  rw [integral_integral_swap hi, ←complexL2_integral_norm_sq,←integral_const_mul]
  refine integral_mono hi.integral_prod_right ((square_integrable u).const_mul _) ?_
  intro y
  change (∫ x, amp s κ x y ^ 2 * ‖u y‖^2) ≤ _
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he := (amp_cts s κ).comp
    (show Continuous (fun x : UnitTorus => (x,y)) by fun_prop)
  simp only [Function.comp_def,Function.uncurry] at he
  have hw : Continuous (window (κ/(6*s)) y) := by unfold window; fun_prop
  exact (integral_mono (ci (he.pow 2)) (ci hw) (fun x => amp_cut hs hk x y)).trans (hb y)

theorem cost_bound (hs : Small s) (hk : 0 < κ) (u : UV)
    (hb : ∀ x, (∫ y, window (κ/(6*s)) x y) ≤ B*s^4)
    (hu : ∀ x, W x s κ u ≤ C) :
    cost s κ u^4 ≤ C^2 * (B*s^4*‖u‖^2) := by
  rw [cost_pow]
  have hw (x) : W x s κ u ^ 4 ≤ C^2 * W x s κ u ^ 2 := by
    rw [show (4:ℕ)=2+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (W_nn x s κ u) (hu x) 2) (sq_nonneg _)
  refine (integral_mono (ci ((W_cts s κ u).pow 4))
    ((ci ((W_cts s κ u).pow 2)).const_mul _) hw).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (average_square hs hk u hb) (sq_nonneg _)

theorem cost_smooth (hs : Small s) (hk : 0 < κ) (f : Field) (hB : 0 < B)
    (hb : ∀ x, (∫ y, window (κ/(6*s)) x y) ≤ B*s^4) :
    cost s κ (l2 f) ^ 4 ≤ (B*s^4)^2 * mass f := by
  have hp := hs.pos
  let a := κ/(6*s)
  have ha : 0 ≤ a := by unfold a; positivity
  have he (x : UnitTorus) : W x s κ (l2 f)^4 ≤ B*s^4 * weighted a x f 4 := by
    have hw := W_shell hs hk f x x
    rw [show window (κ/(6*s)) x x = 1 by simp [window],one_mul] at hw
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hw 2).trans (weighted_sq a x f (by positivity) (hb x))
  rw [cost_pow]
  refine (integral_mono (ci ((W_cts _ _ _).pow 4))
    ((ci (weighted_cts a f)).const_mul _) he).trans ?_
  rw [integral_const_mul,sq (B*s^4),mul_assoc (B*s^4) (B*s^4)]
  exact mul_le_mul_of_nonneg_left (weighted_integral_bound ha f hb) (by positivity)

end Critical.Shield.Spatial.Quartic
