import Critical.ClockProfile

/-! The two terms linear in the kinetic projection cancel before dividing
by the variance. In particular a bound on the unnormalised trace propagates
without a Grönwall term. -/
noncomputable section
namespace Critical.TwoLoop.Profile
open Set
set_option maxHeartbeats 370000

variable {i z b E J α U P C N K δ l u ω t : ℝ}

theorem projection_cancel (i z : ℝ) : joined i z + binary i z = i^2 := by
  rw [joined,binary,jSlope_eq]
  ring

theorem Fits.project (h : Fits i C b z E J α U P) (hb : 0 < b) :
    |b*(U+b*P)| ≤ b*(i^2*b+2*C*E) := by
  rw [abs_mul,abs_of_pos hb]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have he : U+b*P = b*i^2+((U-b*joined i z)+b*(P-binary i z)) := by
    conv => rhs; rw [← projection_cancel i z]
    ring
  rw [he,abs_le]
  constructor <;> linarith only [abs_le.mp h.joined_fit,abs_le.mp h.product,
    mul_nonneg hb.le (sq_nonneg i)]

def slope (i C N l u ω t : ℝ) : ℝ :=
  C^2/N*((i^2+2*C)/N + 2*ω*Real.exp (-ω*(t-l)) + 2*ω*Real.exp (-ω*(u-t)))

def primitive (i C N l u ω t : ℝ) : ℝ :=
  C^2/N*((i^2+2*C)/N*t - 2*Real.exp (-ω*(t-l)) + 2*Real.exp (-ω*(u-t)))

theorem derivative (i C N l u ω t : ℝ) :
    HasDerivAt (primitive i C N l u ω) (slope i C N l u ω t) t := by
  have ha := (hasDerivAt_id' t).const_mul ((i^2+2*C)/N)
  have hl := ((((hasDerivAt_id' t).sub_const l).const_mul (-ω)).exp).const_mul 2
  have hu := ((((hasDerivAt_id' t).const_sub u).const_mul (-ω)).exp).const_mul 2
  convert ((ha.sub hl).add hu).const_mul (C^2/N) using 1
  unfold slope
  ring

theorem Fits.derivative_bound (h : Fits i C b z (price b ω l u t) J α U P)
    (hc : 0 < C) (hn : C ≤ N) (hw : 0 < ω) (hb : 0 < b) (hu : b ≤ C/N) :
    |b*(U+b*P)| ≤ slope i C N l u ω t := by
  have hn' := hc.trans_le hn
  have h₁ : b ≤ 1 := hu.trans ((div_le_one hn').mpr hn)
  have h₂ : b^(5/4:ℝ) ≤ C/N :=
    ((Real.rpow_le_rpow_of_exponent_ge hb h₁ (by norm_num : (1:ℝ) ≤ 5/4)).trans_eq
      (Real.rpow_one _)).trans hu
  have h₃ : price b ω l u t ≤ C/N + ω*Real.exp (-ω*(t-l)) + ω*Real.exp (-ω*(u-t)) :=
    add_le_add (add_le_add h₂ le_rfl) le_rfl
  refine (h.project hb).trans ((mul_le_mul hu (add_le_add
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) ?_ (by positivity)).trans_eq ?_)
  · unfold price; positivity
  · unfold slope
    ring

theorem primitive_diff {a d : ℝ} (hc : 0 < C) (hn : 0 < N) (hw : 0 < ω)
    (hl : l ≤ a) (hu : d ≤ u) (ht : d-a ≤ 4*N) :
    primitive i C N l u ω d - primitive i C N l u ω a ≤
      C^2*((i^2+2*C)*4+4)/N := by
  have hh : (i^2+2*C)/N*(d-a) ≤ (i^2+2*C)*4 := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (i^2+2*C)/N)).trans_eq ?_
    field_simp
    ring
  have ha := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hw.le) (sub_nonneg.mpr hl))
  have hd := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hw.le) (sub_nonneg.mpr hu))
  unfold primitive
  rw [← mul_sub,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hn]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [hh,ha,hd,Real.exp_pos (-ω*(d-l)),Real.exp_pos (-ω*(u-a))]) (sq_nonneg C)

end Critical.TwoLoop.Profile
