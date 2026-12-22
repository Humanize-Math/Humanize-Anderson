import PaperAlignment.FiniteBubble

/-! Convex interpolation on the full physical mollifier class. All
members use common support and supremum bounds. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1400000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries}

def segment (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) : UnitTorusMollifier where
  φ x := (1-h)*m.φ x + h*n.φ x
  radius := max m.radius n.radius
  bound := max m.bound n.bound
  radius_nonneg := m.radius_nonneg.trans (le_max_left _ _)
  support x hx := by
    rw [m.support x ((le_max_left _ _).trans_lt hx),
        n.support x ((le_max_right _ _).trans_lt hx)]
    ring
  bounded x := by
    have hc := sub_nonneg.mpr hh.2
    have hm := (le_abs_self _).trans ((m.bounded x).trans (le_max_left m.bound n.bound))
    have hn := (le_abs_self _).trans ((n.bounded x).trans (le_max_right m.bound n.bound))
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hc (m.nonneg x)) (mul_nonneg hh.1 (n.nonneg x)))]
    nlinarith only [mul_le_mul_of_nonneg_left hm hc,mul_le_mul_of_nonneg_left hn hh.1]
  smooth := (contDiff_const.mul m.smooth).add (contDiff_const.mul n.smooth)
  even x := by rw [m.even,n.even]
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr hh.2) (m.nonneg x))
    (mul_nonneg hh.1 (n.nonneg x))
  mass := by
    rw [integral_add ((density_int m).const_mul _) ((density_int n).const_mul _),
      integral_const_mul,integral_const_mul,m.mass,n.mass]
    ring

def drift (x : X) := n.φ x - m.φ x

theorem drift_zero : Integrable (drift m n) ∧ (∫ x, drift m n x) = 0 ∧
    ∀ x, drift m n (-x) = drift m n x := by
  refine ⟨(density_int n).sub (density_int m),?_,?_⟩
  · unfold drift
    rw [integral_sub (density_int n) (density_int m),n.mass,m.mass,sub_self]
  intro x
  rw [drift,n.even,m.even]
  rfl

theorem segment_transform (hh : t ∈ Icc (0:ℝ) 1) (p : X) :
    transform (segment m n t hh) p =
      ((1-t:ℝ):ℂ)*transform m p + (t:ℂ)*transform n p := by
  have he (x : X) : twisted (segment m n t hh) p x =
      ((1-t:ℝ):ℂ)*twisted m p x + (t:ℂ)*twisted n p x := by
    simp only [twisted,segment,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  unfold transform
  simp_rw [he]
  rw [integral_add ((twisted_int m p).const_mul _) ((twisted_int n p).const_mul _),
     integral_const_mul,integral_const_mul]

def quartic (x y t : ℝ) := (((1-t)*x + t*y)^4 + ((1-t)*x+t*y)^2) / 2

theorem density_real (p : X) :
    density m p = ((transform m p).re^4 + (transform m p).re^2)/2 := by
  have hi := congrArg Complex.im (transform_conj m p)
  rw [Complex.conj_im] at hi
  have hz : (transform m p).im = 0 := by linarith
  rw [density,spectrum,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hz]
  ring

theorem segment_density (hh : t ∈ Icc (0:ℝ) 1) (p : X) :
    density (segment m n t hh) p = quartic (transform m p).re (transform n p).re t := by
  rw [density_real,segment_transform]
  simp [Complex.mul_re,quartic]

end Critical.TwoLoop.Return.FinitePart
