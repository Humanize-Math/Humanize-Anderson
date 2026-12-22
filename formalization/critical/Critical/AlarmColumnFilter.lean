import Critical.AlarmColumnStart

/-! Interpolating the microscopic fourth moment with the spatial
mixing bound. The powers 3 and 5 below refer to the fourth root of
the cutoff length. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass ComplexConjugate Topology
local instance colFilterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 860000

def fourthRoot (n : ℝ) := Real.exp (Real.log n/4)

theorem fourthRoot_top : Tendsto fourthRoot atTop atTop :=
  Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))

variable {M K E n α x A : ℝ}

theorem fourthRoot_four (hn : 0 < n) : fourthRoot n ^ 4 = n := by
  rw [fourthRoot,← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(Real.log n/4) = Real.log n by
    norm_num; ring,Real.exp_log hn]

theorem fourthRoot_two (hn : 0 < n) : fourthRoot n ^ 2 = Real.sqrt n := by
  rw [← Real.sqrt_sq (sq_nonneg (fourthRoot n)),← pow_mul,
    show (2:ℕ)*2 = 4 from rfl,fourthRoot_four hn]

theorem fourthRoot_ge (hn : 1 ≤ n) : 1 ≤ fourthRoot n :=
  Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg hn) (by norm_num))

private theorem split_estimate {b X t : ℝ} (k : ℕ) (hk : k ≤ 15)
    (hn : 1 ≤ n) (hα : 0 < α) (ha : 0 ≤ A) (hb : 0 < b)
    (hu : X ≤ A / fourthRoot n ^ (k+1) / b)
    (hf : startWidth α n ≤ t → X ≤ A / b * Real.exp (-(α*t))) :
    X ≤ A / fourthRoot n ^ k / b * Real.exp (-(α*t/16)) := by
  have he : α*startWidth α n = 4*Real.log n := by
    unfold startWidth
    field_simp
  have hx : 0 < fourthRoot n := Real.exp_pos _
  rcases le_or_gt (startWidth α n) t with h|h
  · refine (hf h).trans ?_
    rw [div_right_comm A,div_eq_mul_inv (A/b),mul_assoc,fourthRoot,
      ← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg ha hb.le)
    have hh : (k:ℝ) ≤ 15 := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left h hα.le,he,
      mul_le_mul_of_nonneg_right hh (Real.log_nonneg hn)]
  · refine hu.trans ?_
    rw [pow_succ,← div_div,div_right_comm _ (fourthRoot _),div_eq_mul_inv (_/b),
      fourthRoot,← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left h.le hα.le,he])) (by positivity)

def nearPrice (M K E : ℝ) := nearSeed M + 3*K*E + 4*K^2*E

theorem nearPrice_nonneg (hm : 0 ≤ M) (hk : 0 ≤ K) (he : 0 ≤ E) :
    0 ≤ nearPrice M K E := by have := nearSeed_nonneg hm; unfold nearPrice; positivity

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator}

namespace StartColumn
variable (h : StartColumn μ V x n M K E α) (hn : 1 ≤ n)
    (hk : 0 ≤ K) (he : 0 ≤ E) (hα : 0 < α)

include h hn hk he hα

theorem pair (p q : UnitTorus) :
    ‖pairValue μ (evaluation μ V x) p q‖ ≤
      (nearPrice M K E / fourthRoot n ^ 3 / Real.exp x ^ 4) * radial (α/64) (Real.exp x) (p-q) := by
  let R := dist p q/4
  let w := Real.exp x
  have hw : 0 < w := Real.exp_pos _
  have hR : R ≤ dist p q := by unfold R; linarith only [dist_nonneg (x := p) (y := q)]
  have heq : radial (α/64) w (p-q) = Real.exp (-(α*(R/w)/16)) := by
    rw [radial,dist_zero_right,← dist_eq_norm]
    unfold R
    ring_nf
  rw [heq]
  have hm := h.fourth.bound
  have hu := nearSeed_nonneg hm
  have ht := zero_lt_one.trans_le hn
  have hj : 0 < fourthRoot n := Real.exp_pos _
  refine split_estimate 3 (by decide) hn hα (nearPrice_nonneg hm hk he) (by positivity) ?_ ?_
  · rw [le_div_iff₀' (by positivity),le_div_iff₀' (by positivity),← mul_assoc,
      show fourthRoot n^(3+1)*Real.exp x^4 = (Real.sqrt n*Real.exp x^2)^2 by
        rw [← fourthRoot_two ht]; ring]
    exact (h.fourth.pair p q).trans (by unfold nearPrice; linarith only [mul_nonneg hk he,mul_nonneg (sq_nonneg K) he])
  · intro hu'
    have h₀ := (h.mixes.data p q q R ((le_div_iff₀ hw).mp hu') hR hR).pair
    refine h₀.trans ?_
    rw [show 3*(K/(Real.exp x)^2)*(E/(Real.exp x)^2*Real.exp (-(α*(R/w)))) =
      3*K*E/w^4 * Real.exp (-(α*(R/w))) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
      unfold nearPrice; linarith only [hu,mul_nonneg (sq_nonneg K) he]) (by positivity)) (by positivity)

theorem triple (p q r : UnitTorus) :
    ‖tripleValue μ (evaluation μ V x) p q r‖ ≤
      (nearPrice M K E / fourthRoot n ^ 5 / Real.exp x ^ 6) * radial (α/64) (Real.exp x) (p-q) *
        radial (α/64) (Real.exp x) (r-p) := by
  let R := (dist p q+dist r p)/4
  let w := Real.exp x
  have hw : 0 < w := Real.exp_pos _
  have hR : 4*R ≤ dist p q+dist r p := by unfold R; linarith
  have heq : radial (α/64) w (p-q) * radial (α/64) w (r-p) =
      Real.exp (-(α*(R/w)/16)) := by
    rw [radial,radial,dist_zero_right,dist_zero_right,← dist_eq_norm,← dist_eq_norm,← Real.exp_add]
    unfold R
    ring_nf
  rw [mul_assoc,heq]
  have hm := h.fourth.bound
  have hu := nearSeed_nonneg hm
  have ht := zero_lt_one.trans_le hn
  have hj : 0 < fourthRoot n := Real.exp_pos _
  refine split_estimate 5 (by decide) hn hα (nearPrice_nonneg hm hk he) (by positivity) ?_ ?_
  · rw [le_div_iff₀' (by positivity),le_div_iff₀' (by positivity),← mul_assoc,
      show fourthRoot n^(5+1)*Real.exp x^6 = (Real.sqrt n*Real.exp x^2)^3 by
        rw [← fourthRoot_two ht]; ring]
    exact (h.fourth.cubic p q r).trans (by unfold nearPrice; linarith only [mul_nonneg hk he,mul_nonneg (sq_nonneg K) he])
  · intro hu'
    have h₀ := h.mixes.cubic_far p q r ((le_div_iff₀ hw).mp hu') hR
    refine h₀.trans ?_
    rw [show 4*(K/(Real.exp x)^2)^2*(E/(Real.exp x)^2*Real.exp (-(α*(R/w)))) =
      4*K^2*E/w^6 * Real.exp (-(α*(R/w))) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
      unfold nearPrice; linarith only [hu,mul_nonneg hk he]) (by positivity)) (by positivity)

theorem costs {C : ℝ} (d : SpatialCost (α/64) C) :
    LocalizedCost x (C*nearPrice M K E / fourthRoot n^3) (covariant μ V x) ∧
    volumeCost (connectedThird μ V x) ≤ radiusTime x * (C^2*nearPrice M K E / fourthRoot n^5) := by
  have ha := nearPrice_nonneg h.fourth.bound hk he
  have hj : 0 < fourthRoot n := Real.exp_pos _
  rw [mul_div_assoc,mul_div_assoc (C^2)]
  exact ⟨d.pair (h.fourth.regular.pair_formula μ x) (by positivity) (h.pair hn hk he hα),
    d.triple (h.fourth.regular.triple_formula μ x) (by positivity) (h.triple hn hk he hα)⟩

end StartColumn
end Critical.Shield.Alarm.Mass
