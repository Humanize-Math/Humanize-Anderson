import Critical.TwoLoop
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Positivity

/-!
# Scalar heat integrals for the joined fourth cumulant

After Gaussian integration, the determinant is affine in the source
time. We evaluate its inverse square first, then all ten columns of the
tree table (the last two as a sum). The mixed columns are reduced to a
single antiderivative so the individual logarithmic integrals need not
be evaluated separately.
-/

noncomputable section
namespace Critical.TwoLoop
open Real MeasureTheory Set

private def UnitValue (f : ℝ → ℝ) (v : ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧ (∫ x in (0:ℝ)..1, f x) = v

private theorem UnitValue.sub {f g : ℝ → ℝ} {a b : ℝ}
    (hf : UnitValue f a) (hg : UnitValue g b) :
    UnitValue (fun x => f x - g x) (a-b) :=
  ⟨hf.1.sub hg.1, by rw [intervalIntegral.integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private theorem UnitValue.scale {f : ℝ → ℝ} {a : ℝ} (hf : UnitValue f a) (b : ℝ) :
    UnitValue (fun x => b * f x) (b*a) :=
  ⟨hf.1.const_mul b, by rw [intervalIntegral.integral_const_mul, hf.2]⟩

private theorem UnitValue.change {f g : ℝ → ℝ} {a b : ℝ} (hf : UnitValue f a)
    (hfg : ∀ x, 0 ≤ x → f x = g x) (hab : a = b) : UnitValue g b := by
  have he : EqOn f g (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => hfg x hx.1
  refine ⟨hf.1.congr ?_, by rw [← intervalIntegral.integral_congr he, hf.2, hab]⟩
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hfg x hx.1.le

private theorem val_const (c : ℝ) : UnitValue (fun _ => c) c :=
  ⟨intervalIntegrable_const, by simp⟩

private theorem val_recip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    UnitValue (fun x => 1/(a+b*x)) ((log (a+b)-log a)/b) := by
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    refine continuousOn_const.div (by fun_prop) ?_
    intro x hx
    have := hx.1
    positivity
  · rw [intervalIntegral.integral_comp_add_mul (fun y : ℝ => 1/y) hb.ne' a]
    simp only [mul_zero, mul_one, add_zero, smul_eq_mul]
    rw [integral_one_div_of_pos ha (by positivity), log_div (by positivity) ha.ne']
    ring

private theorem val_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    UnitValue (fun x => log (a+b*x)) (((a+b)*log (a+b)-a*log a-b)/b) := by
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    refine ContinuousOn.log (by fun_prop) ?_
    intro x hx
    have := hx.1
    positivity
  · rw [intervalIntegral.integral_comp_add_mul log hb.ne' a]
    simp only [mul_zero, mul_one, add_zero, smul_eq_mul, integral_log]
    ring

/-- Average inverse square of an affine, positive determinant.
The formula also covers the case of zero slope. -/
theorem affine_inverse_square {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ v in (0:ℝ)..1, 1/(a+b*v)^2) = 1/(a*(a+b)) := by
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun v => v/(a*(a+b*v))) (1/(a+b*x)^2) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have hx0 := hx.1
    have hg := ((((hasDerivAt_id' x).const_mul b).const_add a).const_mul a)
    convert (hasDerivAt_id' x).div hg (by dsimp; positivity) using 1
    field_simp
    ring
  have hi : IntervalIntegrable (fun x => 1/(a+b*x)^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    refine continuousOn_const.div (by fun_prop) ?_
    intro x hx
    have := hx.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

private theorem val_square {a : ℝ} (ha : 0 < a) :
    UnitValue (fun x => 1/(a+x)^2) (1/(a*(a+1))) := by
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    refine continuousOn_const.div (by fun_prop) ?_
    intro x hx
    have := hx.1
    positivity
  · simpa only [one_mul] using affine_inverse_square ha zero_le_one

def heat (a b c d u w : ℝ) : ℝ :=
  1/((1+b^2*u+d^2*w)*(1+(a^2+b^2)*u+(c^2+d^2)*w+(a*d-b*c)^2*u*w))

def cell (a b c d : ℝ) : ℝ :=
   ∫ u in (0:ℝ)..1, ∫ w in (0:ℝ)..1, heat a b c d u w

private theorem cell_eq {a b c d : ℝ} {F : ℝ → ℝ} {v : ℝ} (h : UnitValue F v)
    (hi : ∀ u, 0 ≤ u → UnitValue (heat a b c d u) (F u)) : cell a b c d = v := by
  unfold cell
  rw [← h.2]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun u hu => (hi u hu.1).2

theorem cell_00 : cell 0 0 0 0 = 1 := by
  apply cell_eq (val_const 1)
  intro u _
  exact (val_const 1).change (by simp [heat]) rfl

theorem cell_0L : cell 0 0 0 1 = 1/2 := by
  apply cell_eq (val_const (1/2))
  intro u _
  refine (val_square zero_lt_one).change (fun w _ => ?_) ?_
  · simp [heat, sq]
  · norm_num

theorem cell_0P : cell 0 0 1 0 = log 2 := by
  apply cell_eq (val_const (log 2))
  intro u _
  exact (val_recip zero_lt_one zero_lt_one).change (by simp [heat]) (by norm_num)

theorem cell_0R : cell 0 0 1 1 = log (3/2) := by
  apply cell_eq (val_const (log (3/2)))
  intro u _
  refine (((val_recip zero_lt_one (show (0:ℝ)<2 by norm_num)).scale 2).sub
    (val_recip zero_lt_one zero_lt_one)).change ?_ ?_
  · intro w hw
    norm_num [heat]
    field_simp
    ring
  · rw [log_div (by norm_num) (by norm_num)]
    norm_num
    ring

theorem cell_LP : cell 0 1 1 0 = log 2/2 := by
  have hv : UnitValue (fun u => log 2 * (1/(1+u)^2)) (log 2/2) := by
    refine ((val_square zero_lt_one).scale (log 2)).change (fun _ _ => rfl) ?_
    ring
  apply cell_eq hv
  intro u hu
  refine ((val_recip zero_lt_one zero_lt_one).scale (1/(1+u)^2)).change ?_ ?_
  · intro w hw
    norm_num [heat]
    field_simp
    ring
  · norm_num
    ring

theorem cell_PP : cell 1 0 1 0 = 3*log 3-4*log 2 := by
  have hv : UnitValue (fun u => log (2+u)-log (1+u)) (3*log 3-4*log 2) := by
    refine ((val_log (show (0:ℝ)<2 by norm_num) zero_lt_one).sub
      (val_log zero_lt_one zero_lt_one)).change (by simp) ?_
    norm_num
    ring
  apply cell_eq hv
  intro u hu
  refine (val_recip (show 0 < 1+u by positivity) zero_lt_one).change (by simp [heat]) ?_
  rw [show 1+u+1 = 2+u by ring, div_one]

theorem cell_LL : cell 0 1 0 1 = 2*log 2-log 3 := by
  have hv : UnitValue (fun u => 1/((1+u)*(1+u+1))) (2*log 2-log 3) := by
    refine ((val_recip zero_lt_one zero_lt_one).sub
      (val_recip (show (0:ℝ)<2 by norm_num) zero_lt_one)).change ?_ ?_
    · intro u hu
      simp only [one_mul]
      field_simp
      ring
    · norm_num
      ring
  apply cell_eq hv
  intro u hu
  exact (val_square (show 0 < 1+u by positivity)).change (by simp [heat, sq]) rfl

theorem cell_RR : cell 1 1 1 1 = 5/2*log 5 - 6*log 3 + 4*log 2 := by
  have h2 : (0:ℝ)<2 := by norm_num
  have h3 : (0:ℝ)<3 := by norm_num
  have hv : UnitValue (fun u => (log (3+2*u)-log (1+2*u))-(log (2+u)-log (1+u)))
      (5/2*log 5 - 6*log 3 + 4*log 2) := by
    refine (((val_log h3 h2).sub (val_log zero_lt_one h2)).sub
      ((val_log h2 zero_lt_one).sub (val_log zero_lt_one zero_lt_one))).change (by simp) ?_
    norm_num
    ring
  apply cell_eq hv
  intro u hu
  refine (((val_recip (show 0 < 1+2*u by positivity) h2).scale 2).sub
    (val_recip (show 0 < 1+u by positivity) zero_lt_one)).change ?_ ?_
  · intro w hw
    norm_num [heat]
    field_simp
    ring
  · rw [show 1+2*u+2 = 3+2*u by ring, show 1+u+1 = 2+u by ring]
    ring

private def mL (a : ℝ) : ℝ := (log (2*a+1) - log (a+1))/a^2
private def mP (a : ℝ) : ℝ := log (2*a+1) - log a - log 2

private theorem mixed_inner_L (u : ℝ) (hu : 0 ≤ u) :
    UnitValue (heat 0 1 1 1 u) (mL (1+u)) := by
  let a := 1+u
  have ha : 0 < a := by dsimp [a]; positivity
  refine ((((val_recip ha (show 0 < a+1 by positivity)).scale (a+1)).sub
    (val_recip ha zero_lt_one)).scale (1/a^2)).change ?_ ?_
  · intro w hw
    norm_num [heat, a]
    field_simp
    ring
  · change _ = mL a
    unfold mL
    rw [show a+(a+1) = 2*a+1 by ring]
    field_simp

private theorem mixed_inner_P (u : ℝ) (hu : 0 ≤ u) :
    UnitValue (heat 1 0 1 1 u) (mP (1+u)) := by
  let a := 1+u
  have ha : 0 < a := by dsimp [a]; positivity
  refine (((val_recip ha (show 0 < a+1 by positivity)).scale (a+1)).sub
    (val_recip zero_lt_one zero_lt_one)).change ?_ ?_
  · intro w hw
    norm_num [heat, a]
    field_simp
    ring
  · change _ = mP a
    unfold mP
    rw [show a+(a+1) = 2*a+1 by ring]
    norm_num
    field_simp

private def mixedPrimitive (a : ℝ) : ℝ :=
  (a-3/2-1/a)*log (2*a+1) + (1+1/a)*log (a+1) +
  (1-a)*log a - a*log 2

private theorem mixed_deriv (a : ℝ) (ha : 0 < a) :
    HasDerivAt mixedPrimitive (mL a + mP a) a := by
  have h := hasDerivAt_id' a
  have hi := (hasDerivAt_const a (1:ℝ)).div h ha.ne'
  have hl := (((h.const_mul 2).add_const 1).log (by dsimp; positivity))
  have hl' := (h.add_const 1).log (by dsimp; positivity)
  have hg := (((((h.sub_const (3/2)).sub hi).mul hl).add
    ((hi.const_add 1).mul hl')).add ((h.const_sub 1).mul (h.log ha.ne'))).sub
      (h.mul_const (log 2))
  convert hg using 1
  unfold mL mP
  field_simp
  ring

theorem cell_mixed : cell 0 1 1 1 + cell 1 0 1 1 = mixedSum := by
  have hL : cell 0 1 1 1 = ∫ u in (0:ℝ)..1, mL (1+u) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun u hu => (mixed_inner_L u hu.1).2
  have hP : cell 1 0 1 1 = ∫ u in (0:ℝ)..1, mP (1+u) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun u hu => (mixed_inner_P u hu.1).2
  have hiL : IntervalIntegrable (fun u => mL (1+u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro x hx
    have := hx.1
    apply ContinuousAt.continuousWithinAt
    unfold mL
    fun_prop (disch := positivity)
  have hiP : IntervalIntegrable (fun u => mP (1+u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro x hx
    have := hx.1
    apply ContinuousAt.continuousWithinAt
    unfold mP
    fun_prop (disch := positivity)
  have hd : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => mixedPrimitive (1+x))
      (mL (1+u)+mP (1+u)) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have := hu.1
    simpa only [mul_one, Function.comp_def] using
      (mixed_deriv (1+u) (by positivity)).comp u ((hasDerivAt_id' u).const_add 1)
  rw [hL, hP, ← intervalIntegral.integral_add hiL hiP,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hiL.add hiP)]
  norm_num [mixedPrimitive, mixedSum]
  ring

/-- Plug all ten determinant integrals into the enumerated histogram. -/
def heatValue (t : Counts) : ℝ :=
  t.zz*cell 0 0 0 0 + t.zl*cell 0 0 0 1 + t.zp*cell 0 0 1 0 + t.zr*cell 0 0 1 1 +
  t.lp*cell 0 1 1 0 + t.pp*cell 1 0 1 0 + t.ll*cell 0 1 0 1 + t.rr*cell 1 1 1 1 +
  t.lr*cell 0 1 1 1 + t.pr*cell 1 0 1 1

theorem heatValue_eq (t : Counts) :
    heatValue t = joinedValue t (cell 0 1 1 1) (cell 1 0 1 1) := by
  unfold heatValue joinedValue
  rw [cell_00, mul_one, cell_0L, cell_0P, cell_0R, cell_LP, cell_PP, cell_LL, cell_RR]

def heatVariance (i z : ℝ) : ℝ :=
  4*i*(binary i z + meanTerm i z + i*heatValue (combine (table configA) (table configB))) +
  8*alphaOne i z

theorem heat_clock_coefficient {i : ℝ} (hi : i ≠ 0) (z : ℝ) :
    (heatVariance i z - 2*kinetic i z) / (8*i)^2 = 21/32 := by
  unfold heatVariance
  rw [heatValue_eq]
  exact clock_coefficient hi z _ _ cell_mixed

end Critical.TwoLoop
