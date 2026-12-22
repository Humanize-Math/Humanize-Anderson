import Critical.AlarmForceArity

/-! Accounting for spatial weights and the powers of the heat radius
in the projected cumulant hierarchy. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open MeasureTheory PAM4D FixedMass
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {V : Z → UnitTorusOperator}
  {x b R M E T F κ A B : ℝ}

private theorem times {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a‖ * ‖b‖ ≤ A * B :=
  mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

private theorem weigh {G K S : ℝ} {a : ℕ} {p q r s : UnitTorus}
    (hg : 0 ≤ G) (h : G ≤ K) (hs : S ≤ loss κ (Real.exp x) p q (r,s)) :
    G * (S / Real.exp x^a) ≤ K / Real.exp x^a * loss κ (Real.exp x) p q (r,s) := by
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left hs hg).trans
    (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

theorem Arity.reduce (h : Arity μ V x b R M E T F κ)
    (t : Sizes R M E T F A B) (hk : 0 < κ) : Local μ V x b A B κ := by
  have hm := mul_nonneg t.mean t.pair
  have ht := mul_nonneg t.mean t.cubic
  have he := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) t.pair) t.defect
  constructor
  · intro p q r s
    have d := geometry hk (Real.exp_pos x) p q r s
    constructor
    · exact (h.edgeCol p q r s).trans (weigh t.cubic t.third d.left)
    · refine (times (h.meanEntry p r) (h.colConj q s).bound).trans (le_trans (le_of_eq ?_) (weigh hm t.one_two d.direct))
      ring
    · refine (times (h.edgeProbe p q r).bound (h.meanCol s)).trans (le_trans (le_of_eq ?_) (weigh hm t.one_two d.left))
      ring
  · intro p q r s
    have d := geometry hk (Real.exp_pos x) p q r s
    constructor
    · exact (h.edgeFour p q r s).trans (weigh t.quartic t.fourth d.left)
    · refine (times (h.meanEntry p r) (h.colMarked q s)).trans (le_trans (le_of_eq ?_) (weigh ht t.one_three d.direct))
      ring
    · refine (times (h.edgeMarked p q r) (h.meanCol s)).trans (le_trans (le_of_eq ?_) (weigh ht t.one_three d.left))
      ring
    · refine ((h.edgeMark p r).pair (h.colConj q s)).trans (le_trans (le_of_eq ?_) (weigh he t.two_two d.direct))
      ring
    · refine ((h.edgeProbe p q r).pair (h.colMark s)).trans (le_trans (le_of_eq ?_) (weigh he t.two_two d.left))
      ring
  · intro p q r s
    have d := geometry hk (Real.exp_pos x) p q r s
    constructor
    · exact (h.centerFour p q r s).trans (weigh t.quartic t.fourth d.left)
    · refine (times (h.meanRow r) (h.colBoth p q s)).trans (le_trans (le_of_eq ?_) (weigh ht t.one_three d.right))
      ring
    · refine (times (h.rowBoth p q r) (h.meanCol s)).trans (le_trans (le_of_eq ?_) (weigh ht t.one_three d.left))
      ring
    · refine ((h.rowProbe p r).pair (h.colConj q s)).trans (le_trans (le_of_eq ?_) (weigh he t.two_two d.direct))
      ring
    · refine ((h.rowConj q r).pair (h.colProbe p s)).trans (le_trans (le_of_eq ?_) (weigh he t.two_two d.cross))
      ring

end Critical.Shield.Alarm.Mass.Force
