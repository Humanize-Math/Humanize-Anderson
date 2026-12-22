import Critical.ClockBoxSquare

/-! Uniform drifted quadrature for both gaps of the joined tree. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}


namespace BoxSum
open Twist
variable {a b c e u w : ℝ}


theorem price (r : Rule G t d) (hu : 0 ≤ u) (hw : 0 ≤ w) (i j k : Grid 4) :
    |gauss G t 1 k * gauss G t u i * gauss G t w j| ≤ gauss G t 1 k := by
  have hp (s : ℝ) (l : Grid 4) : 0 < gauss G t s l := Real.exp_pos _
  have hx {s : ℝ} (hs : 0 ≤ s) (l : Grid 4) : gauss G t s l ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
      (arg_nonneg r.wide r.time _))
  rw [abs_of_pos (mul_pos (mul_pos (hp _ _) (hp _ _)) (hp _ _)),mul_assoc]
  exact mul_le_of_le_one_right (hp _ _).le (mul_le_one₀ (hx hu i) (hp _ _).le (hx hw j))

theorem quadrature (r : Rule G t d) {k : Grid 4} {f g : Grid 4 → Grid 4}
    (hf : Mix k f a b) (hg : Mix k g c e) (hb : b^2 ≤ 1) (he : e^2 ≤ 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    Approx (wt G t) (fun l => gauss G t 1 l * gauss G t u (f l) * gauss G t w (g l))
      (κ*((1/(pivot b e u w)^2)*eRaw G k (ratio a b c e u w) t)) (4000*d^2) := by
  have hd := r.step
  have hp := pivot_ge b e u w
  have hp' := zero_lt_one.trans_le hp
  have hl : pivot b e u w ≤ 3 := by
    rw [pivot,max_eq_right hu.1,max_eq_right hw.1]
    linarith only [mul_le_mul hb hu.2 hu.1 zero_le_one,mul_le_mul he hw.2 hw.1 zero_le_one]
  have hh : 2*d^2 ≤ 1/4096 := by
    linarith only [pow_le_pow_left₀ hd.le r.small 2]
  have hh' : t * pivot b e u w ≤ (2*d^2)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hl r.time.le,r.window,r.time]
  have hc := Twist.calibration (drift a b c e u w • point k) r.positive r.wide r.symm
    r.time hp' (by positivity) hh hh'
  have hu' : κ/(pivot b e u w)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact κ_le.trans (one_le_pow₀ hp)
  have ht : 0 < eRaw G k (ratio a b c e u w) t := Real.exp_pos _
  have ht' : eRaw G k (ratio a b c e u w) t ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
      (sub_nonneg.mpr (ratio_ge _ _ _ _ _ _)) (arg_nonneg r.wide r.time k)))
  constructor
  · exact Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
      (fun l => (le_abs_self _).trans (price r hu.1 hw.1 _ _ _)) r.ordinary.summable
  simp_rw [complete hf hg hu.1 hw.1 r.symm,tsum_mul_left]
  rw [mul_left_comm,show κ * (1 / pivot b e u w ^ 2 * eRaw G k (ratio a b c e u w) t) =
    eRaw G k (ratio a b c e u w) t * (κ/pivot b e u w ^ 2) by ring,← mul_sub,abs_mul,abs_of_pos ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans
    (hc.trans ((mul_le_of_le_one_right (by positivity) hu').trans_eq (by ring)))

end BoxSum
end Critical.TwoLoop.Quadrature

