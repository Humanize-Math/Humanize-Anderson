import Critical.AlarmForceRadial

/-! Local moments at the two new endpoints imply the source bounds.
The positive part in the cost allows either ordering of the disconnected pairs. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest Modes
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x b A B κ δ γ J C : ℝ}

def loss (κ w : ℝ) (p q : UnitTorus) (y : Pair) :=
  Real.exp (-κ * max 0 (dist p q/w + dist p y.1/w - 2*dist y.1 y.2/w))

theorem loss_anchor (hd : 0 < δ) (hκ : δ ≤ κ) (w : ℝ) (p q : UnitTorus) (y : Pair) :
    loss κ w p q y ≤ anchor δ w p q y := by
  rw [loss,anchor,radial_shift,radial_shift,dist_comm q p,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_right (neg_le_neg hκ) (le_max_left _ _)).trans ?_
  refine (mul_le_mul_of_nonpos_left (le_max_right _ _) (neg_nonpos.mpr hd.le)).trans_eq ?_
  ring

structure Pointwise (μ : Measure Z) (V : Z → UnitTorusOperator) (x b A B κ : ℝ) : Prop where
  third : ∀ p q y, ‖side μ V x p q y‖ ≤ A / Real.exp x^10 * loss κ (Real.exp x) p q y
  outer : ∀ p q y, ‖outerError μ V x b p q y‖ ≤ B / Real.exp x^8 * loss κ (Real.exp x) p q y
  inner : ∀ p q y, ‖midError μ V x b p q y‖ ≤ B / Real.exp x^8 * loss κ (Real.exp x) p q y

theorem Pointwise.source {G : KineticMatrix} (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG)
    (s : Pointwise μ V x b A B κ) (h : Inputs V D a x)
    (h₀ : ∀ p, (∫ z, evaluation μ D x z p ∂μ) = 0)
    (d : SpatialCost δ C) (hκ : δ ≤ κ) (hg : 3*δ ≤ γ) (hd : 0 ≤ J)
    (hk : ∀ y, ‖kernel a x y‖ ≤ J/(Real.exp x)^2 * Real.exp (-γ*(dist y.1 y.2/Real.exp x)))
    (hA : 0 ≤ A) (hB : 0 ≤ B) {A' B' : ℝ} (ha' : 2*J*C^2*A ≤ A') (hb' : 3*J*C^2*B ≤ B') :
    SourceBounds μ V D a x b A' B' δ := by
  let w := Real.exp x
  have hw : 0 < w := Real.exp_pos _
  have pay {p q : UnitTorus} {E : ℝ} {F : Pair → ℂ}
      (he : 0 ≤ E) (hf : ∀ y, ‖F y‖ ≤ E * loss κ w p q y) :
      expense a x F ≤ J*C^2 * (E*w^6) * radial δ w (p-q) :=
    decay_pay d hg hd hk he (fun y => (hf y).trans
      (mul_le_mul_of_nonneg_left (loss_anchor d.positive hκ w p q y) he))
  constructor
  · intro p q
    have hc : 0 ≤ A/w^10 := by positivity
    refine (h.two_bound h₀ p q).trans
      ((add_le_add (pay hc (s.third p q)) (pay hc (s.third q p))).trans ?_)
    rw [radial_swap p q,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (radial_pos _ _ _).le
    refine le_trans ?_ (div_le_div_of_nonneg_right ha' (by positivity : 0 ≤ w^4))
    exact le_of_eq (by field_simp; ring)
  · filter_upwards [wick_ae a x] with p hp
    intro q
    rw [← hp q]
    have hc : 0 ≤ B/w^8 := by positivity
    refine (h.three_symmetric h₀ hG ha b q (q-p)).trans ((add_le_add
      (add_le_add (pay hc (s.outer _ _)) (pay hc (s.outer _ _)))
      (pay hc (s.inner _ _))).trans ?_)
    rw [radial_swap q (q-p),sub_sub_cancel,← add_mul,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (radial_pos _ _ _).le
    refine le_trans ?_ (div_le_div_of_nonneg_right hb' (by positivity : 0 ≤ w^2))
    exact le_of_eq (by field_simp; ring)

end Critical.Shield.Alarm.Mass.Force
