import Critical.ClockProfilePhase

/-! Cancellation at mode zero in the cosine finite difference. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


def allowance (k : Grid 4) :=
  Real.exp (rate k)*((torusOperatorModeLipschitzConstant k : ℝ)^2/2 + rate k)

theorem allowance_nonneg : 0 ≤ allowance k := by
  have := rate_pos k
  unfold allowance
  positivity

theorem heat_price (hw : radiusTime x ≤ 1) :
    |Real.exp (rate k * radiusTime x)-1| ≤
      Real.exp (rate k) * rate k * radiusTime x := by
  have h := rate_pos k
  have h₀ := Mass.pos x
  let t := rate k*radiusTime x
  have ht : 0 ≤ t := mul_nonneg h h₀.le
  have hu : t ≤ rate k := mul_le_of_le_one_right h hw
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)),mul_assoc]
  change Real.exp t-1 ≤ Real.exp (rate k)*t
  exact (show Real.exp t-1 ≤ Real.exp t*t by linarith only [he]).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) ht)

def test (x : ℝ) (k : Grid 4) (p : Edge) : ℂ :=
  read x 0 p - (read x k p + read x (-k) p)/2

theorem test_cont (x : ℝ) : Continuous (test x k) :=
  (read_cont 0 x).sub (((read_cont k x).add (read_cont (-k) x)).div_const _)

theorem test_bound (hw : radiusTime x ≤ 1) (p : Edge) :
    ‖test x k p‖ ≤ allowance k*(radiusTime x+dist p.1 p.2^2) := by
  let u := Real.exp (rate k*radiusTime x)
  have he : test x k p = ((1-u*(wave k p).re:ℝ):ℂ) := by
    rw [test,read_zero,read_neg,Complex.add_conj]
    simp only [read,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,u]
    ring
  have h := rate_pos k
  have h₀ := Mass.pos x
  have hu : u ≤ Real.exp (rate k) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right h hw)
  have hp := wave_cos k p
  have hi := heat_price k hw
  have hh : |1-u*(wave k p).re| ≤ |u-1| + u*|(wave k p).re-1| := by
    have := abs_sub_le 1 u (u*(wave k p).re)
    rw [abs_sub_comm 1 u,abs_sub_comm u (u*_),
      show u*(wave k p).re-u = u*((wave k p).re-1) by ring,abs_mul,abs_of_pos (Real.exp_pos _)] at this
    exact this
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  refine hh.trans ((add_le_add hi (mul_le_mul hu hp (abs_nonneg _) (Real.exp_pos _).le)).trans ?_)
  unfold allowance
  linarith only [mul_nonneg (mul_nonneg (Real.exp_pos (rate k)).le h) (sq_nonneg (dist p.1 p.2)),
    mul_nonneg (mul_nonneg (Real.exp_pos (rate k)).le
      (sq_nonneg (torusOperatorModeLipschitzConstant k:ℝ))) h₀.le]

end Projection

end Critical.TwoLoop.Physical
