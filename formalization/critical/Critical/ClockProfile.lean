import Critical.ClockReading

/-! §9. The scalar projection of the two-loop profile equations. The
kinetic observable is first kept unnormalised. The quotient rule costs one
extra variance remainder in the final estimate. -/
noncomputable section
namespace Critical.TwoLoop.Profile
open Set
set_option maxHeartbeats 370000

/-- Joined contribution of the first correction of the third cumulant. -/
def third (i z : ℝ) : ℝ :=
  4*i*(integratedBinary i z + integratedMean i z +
    i*heatValue (combine (table configA) (table configB)))

/-- Joined contribution of the first projected covariance. -/
def joined (i z : ℝ) : ℝ := -2*i*(i*(1+3*jSlope)-2*z)

/-- Binary contribution from the leading means. -/
def binary (i z : ℝ) : ℝ := 2*i^2 + 4*(-i)*z

def price (b ω l r t : ℝ) : ℝ :=
  b^(5/4:ℝ) + ω*Real.exp (-ω*(t-l)) + ω*Real.exp (-ω*(r-t))

def var (i b z J α : ℝ) : ℝ := J+8*α - (8*i + b*integratedVariance i z)
def kin (i b z J α U P : ℝ) : ℝ :=
  U+b*P - b*(J+8*α)*z - b*integratedKinetic i z

structure Control (i C N K : ℝ) : Prop where
  positive : 0 < i
  unit : 1 ≤ C
  bound : 16*i ≤ C
  large : 4*C^2 ≤ N
  limit : C ≤ K
  first : 9*C ≤ 4*i*K
  second : 2*C+9*C^2+60*C^3 ≤ 2*i*K

variable {i C N K b z E J α U P : ℝ}

/-- The four estimates use only the separated contractions. -/
structure Fits (i C b z E J α U P : ℝ) : Prop where
  third_fit : |J - (16*i + b*third i z)| ≤ C*E
  mass : |α - (-i + b*integratedAlpha i z)| ≤ C*E
  joined_fit : |U - b*joined i z| ≤ C*E
  product : |b*(P - binary i z)| ≤ C*E

theorem Fits.variance (h : Fits i C b z E J α U P) : |var i b z J α| ≤ (9*C)*E := by
  have he : var i b z J α =
      (J - (16*i + b*third i z)) + 8*(α - (-i + b*integratedAlpha i z)) := by
    change J+8*α - (8*i + b*(third i z + 8*integratedAlpha i z)) = _
    ring
  rw [he,abs_le]
  constructor <;> linarith only [abs_le.mp h.third_fit,abs_le.mp h.mass]

theorem variance_eq (hi : 0 < i) (z : ℝ) :
    integratedVariance i z = 44*i^2 - 16*i*z := by
  rw [integratedVariance_eq]
  have h := (div_eq_iff (show (8*i)^2 ≠ 0 by positivity)).mp
    (heat_clock_coefficient hi.ne' z)
  rw [kinetic_eq] at h
  linarith only [h]

theorem variance_bound (h : Control i C N K) (hz : |z| ≤ C) :
    |integratedVariance i z| ≤ 60*C^2 := by
  have hi := h.positive
  have hc : 0 ≤ C := zero_le_one.trans h.unit
  have he : i ≤ C := by linarith only [hi,h.bound]
  rw [variance_eq hi]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 44*i^2),abs_mul,abs_of_pos (by positivity : 0 < 16*i)]
  have he' := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 16))
    hz (abs_nonneg _) (by positivity)
  linarith only [he',pow_le_pow_left₀ hi.le he 2]

theorem Fits.kinetic (h : Fits i C b z E J α U P)
    (hc : Control i C N K) (hz : |z| ≤ C) (hb : 0 < b) (hu : b ≤ 1) (he : b^2 ≤ E) :
    |kin i b z J α U P| ≤ (2*C+9*C^2+60*C^3)*E := by
  have hn : 0 ≤ C := zero_le_one.trans hc.unit
  have hp := (sq_nonneg b).trans he
  have h₀ : kin i b z J α U P = (U - b*joined i z) + b*(P - binary i z) -
      b*z*var i b z J α - z*b^2*integratedVariance i z := by
    unfold kin joined binary var integratedKinetic
    ring
  have h₁ : |b*z*var i b z J α| ≤ C*(9*C*E) := by
    rw [abs_mul,abs_mul,abs_of_pos hb]
    exact mul_le_mul ((mul_le_mul hu hz (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      h.variance (abs_nonneg _) hn
  have h₂ : |z*b^2*integratedVariance i z| ≤ C*E*(60*C^2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact mul_le_mul (mul_le_mul hz he (sq_nonneg _) hn)
      (variance_bound hc hz) (abs_nonneg _) (by positivity)
  rw [h₀,abs_le]
  constructor <;> linarith only [abs_le.mp h.joined_fit,abs_le.mp h.product,
    abs_le.mp h₁,abs_le.mp h₂]

theorem price_ge {ω : ℝ} (hb : 0 < b) (hu : b ≤ 1) (hw : 0 < ω) (l r t : ℝ) :
    b^2 ≤ price b ω l r t := by
  have hp : b^2 ≤ b^(5/4:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hb hu (by norm_num)
  unfold price
  exact hp.trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity)))

end Critical.TwoLoop.Profile
