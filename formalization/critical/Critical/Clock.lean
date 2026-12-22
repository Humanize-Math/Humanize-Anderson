import Critical.Comparison
import Critical.HeatIntegrals

/-!
# From the two beta equations to a clock estimate, §9

Time is the logarithmic radius. We keep the two errors explicit. The
calculation applies on a single smooth interval, so there is no assumption
of differentiability across a jump of the screening procedure.
-/

noncomputable section
namespace Critical.TwoLoop
open Set MeasureTheory

def X (i b z : ℝ) : ℝ := (b⁻¹ + 2*z) / (8*i)

def betaError (i e f : ℝ) : ℝ := (2*f-e)/(8*i)

def defect (i b z e f : ℝ) : ℝ :=
  betaError i e f - 2*b*z*((21/32)/X i b z)

def residual (i b z e f : ℝ) : ℝ :=
  ((21/32)/X i b z)^2 + (1-(21/32)/X i b z)*defect i b z e f

variable {i b z e f C : ℝ}

theorem X_mul (hi : 0 < i) (hb : 0 < b) :
    (8*i*b)*X i b z = 1+2*b*z := by
  unfold X
  field_simp
  ring

private theorem beta_cancel (hi : 0 < i) (hb : 0 < b) :
    (-(b^2*(8*i+b*heatVariance i z+e))/b^2 + 2*(b*kinetic i z+f))/(8*i) =
    -1-(21/32)*(8*i*b) + betaError i e f := by
  have hh := (div_eq_iff (show (8*i)^2 ≠ 0 by positivity)).mp
    (heat_clock_coefficient hi.ne' z)
  rw [show heatVariance i z = 21/32*(8*i)^2 + 2*kinetic i z by
    exact (sub_eq_iff_eq_add.mp hh)]
  unfold betaError
  field_simp
  ring

/-- Cancel the kinetic correction, then retain the exact quadratic error
when replacing the multiple of b by the reciprocal of X. -/
theorem clockode {B Z : ℝ → ℝ} {t : ℝ} (hi : 0 < i) (hb : 0 < B t)
    (hx : 0 < X i (B t) (Z t))
    (hB : HasDerivAt B ((B t)^2*(8*i+B t*heatVariance i (Z t)+e)) t)
    (hZ : HasDerivAt Z (B t*kinetic i (Z t)+f) t) :
    HasDerivAt (fun s => X i (B s) (Z s))
      (-1-(21/32)/X i (B t) (Z t)+defect i (B t) (Z t) e f) t := by
  have hh : (21/32)*(8*i*B t) = (21/32)/X i (B t) (Z t) +
      2*B t*Z t*((21/32)/X i (B t) (Z t)) := by
    calc
      _ = ((8*i*B t)*X i (B t) (Z t))*((21/32)/X i (B t) (Z t)) := by
        field_simp
        ring
      _ = _ := by rw [X_mul hi hb]; ring
  convert ((hB.inv hb.ne').add (hZ.const_mul 2)).div_const (8*i) using 1
  rw [beta_cancel hi hb, hh]
  unfold defect
  ring

/-- The order b term cancels in the derivative of Φ(X)+t. -/
theorem clock_derivative {B Z : ℝ → ℝ} {t : ℝ} (hi : 0 < i) (hb : 0 < B t)
    (hx : 0 < X i (B t) (Z t))
    (hB : HasDerivAt B ((B t)^2*(8*i+B t*heatVariance i (Z t)+e)) t)
    (hZ : HasDerivAt Z (B t*kinetic i (Z t)+f) t) :
    HasDerivAt (fun s => couplingClock (X i (B s) (Z s)) + s)
      (residual i (B t) (Z t) e f) t := by
  have hd := clockode hi hb hx hB hZ
  convert (hd.sub ((hd.log hx.ne').const_mul (21/32))).add (hasDerivAt_id' t) using 1
  unfold residual
  ring

/-- Once 1 + 2 b z is at least 1/2, the reciprocal is at most 16 i b. -/
theorem clock_reciprocal (hi : 0 < i) (hb : 0 < b) (hx : 1 ≤ X i b z)
    (hs : 1/2 ≤ 1+2*b*z) (hc : 16*i ≤ C) :
    (21/32)/X i b z ≤ C*b := by
  have hx' : 0 < X i b z := zero_lt_one.trans_le hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hb.le)
  rw [div_le_iff₀ hx']
  linarith only [X_mul hi hb (z := z), hs]

theorem residual_bound (hi : 0 < i) (hb : 0 < b) (hx : 1 ≤ X i b z)
    (hs : 1/2 ≤ 1+2*b*z) (hc : 16*i ≤ C) (hz : |z| ≤ C) :
    |residual i b z e f| ≤ 3*(C*b)^2 + |betaError i e f| := by
  let r := (21/32)/X i b z
  have hx' : 0 < X i b z := zero_lt_one.trans_le hx
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_iff₀ hx').mpr (by linarith only [hx])
  have hrb : r ≤ C*b := clock_reciprocal hi hb hx hs hc
  have hm : |2*b*z*r| ≤ 2*(C*b)^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_pos (show 0 < 2*b by positivity)]
    calc
      _ ≤ 2*b*C*(C*b) := mul_le_mul
        (mul_le_mul_of_nonneg_left hz (by positivity)) hrb hr
        (mul_nonneg (by positivity) ((abs_nonneg z).trans hz))
      _ = _ := by ring
  have hd : |defect i b z e f| ≤ |betaError i e f| + 2*(C*b)^2 :=
    (abs_sub _ _).trans (add_le_add le_rfl hm)
  change |r^2 + (1-r)*defect i b z e f| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg r), abs_mul, abs_of_nonneg (sub_nonneg.mpr hr')]
  have hmul := mul_le_of_le_one_left (abs_nonneg (defect i b z e f))
    (sub_le_self 1 hr)
  have hsq := pow_le_pow_left₀ hr hrb 2
  linarith only [hmul, hd, hsq]

/-- A smooth piece in log radius. E and F denote the remainders in the
variance and normalized kinetic beta equations, respectively. -/
structure Segment (i C a d : ℝ) (B Z E F : ℝ → ℝ) : Prop where
  positive : 0 < i
  bound : 16*i ≤ C
  ordered : a ≤ d
  variance_pos : ∀ t ∈ Icc a d, 0 < B t
  large : ∀ t ∈ Icc a d, 1 ≤ X i (B t) (Z t)
  small : ∀ t ∈ Icc a d, 1/2 ≤ 1 + 2*B t*Z t
  kinetic_bound : ∀ t ∈ Icc a d, |Z t| ≤ C
  variance_deriv : ∀ t ∈ Icc a d,
    HasDerivAt B ((B t)^2*(8*i+B t*heatVariance i (Z t)+E t)) t
  kinetic_deriv : ∀ t ∈ Icc a d,
    HasDerivAt Z (B t*kinetic i (Z t)+F t) t
  continuous_error : ContinuousOn (fun t => betaError i (E t) (F t)) (Icc a d)

variable {a d : ℝ} {B Z E F : ℝ → ℝ}

theorem Segment.residual_continuous (S : Segment i C a d B Z E F) :
    ContinuousOn (fun t => residual i (B t) (Z t) (E t) (F t)) (Icc a d) := by
  have hB := HasDerivAt.continuousOn S.variance_deriv
  have hZ := HasDerivAt.continuousOn S.kinetic_deriv
  have hx : ContinuousOn (fun t => X i (B t) (Z t)) (Icc a d) :=
    ((hB.inv₀ (fun t ht => (S.variance_pos t ht).ne')).add
      (continuousOn_const.mul hZ)).div_const _
  have hr : ContinuousOn (fun t => (21/32)/X i (B t) (Z t)) (Icc a d) :=
    continuousOn_const.div hx (fun t ht => (zero_lt_one.trans_le (S.large t ht)).ne')
  exact (hr.pow 2).add ((continuousOn_const.sub hr).mul
    (S.continuous_error.sub (((continuousOn_const.mul hB).mul hZ).mul hr)))

/-- Quantitative version of (clockint) in the X coordinate. The extra
integral of b² is smaller than the integral of b^(5/4) for small b. -/
theorem Segment.clockint (S : Segment i C a d B Z E F) :
    |couplingClock (X i (B d) (Z d)) - couplingClock (X i (B a) (Z a)) + (d-a)| ≤
      ∫ t in a..d, 3*(C*B t)^2 + |betaError i (E t) (F t)| := by
  have hd : ∀ t ∈ uIcc a d, HasDerivAt
      (fun s => couplingClock (X i (B s) (Z s)) + s)
      (residual i (B t) (Z t) (E t) (F t)) t := by
    rw [uIcc_of_le S.ordered]
    intro t ht
    exact clock_derivative S.positive (S.variance_pos t ht)
      (zero_lt_one.trans_le (S.large t ht))
      (S.variance_deriv t ht) (S.kinetic_deriv t ht)
  have hc := S.residual_continuous
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc S.ordered)
  have hB := HasDerivAt.continuousOn S.variance_deriv
  have hg : ContinuousOn (fun t => 3*(C*B t)^2 + |betaError i (E t) (F t)|) (Icc a d) :=
    (continuousOn_const.mul ((continuousOn_const.mul hB).pow 2)).add S.continuous_error.abs
  rw [show couplingClock (X i (B d) (Z d)) - couplingClock (X i (B a) (Z a)) + (d-a) =
      couplingClock (X i (B d) (Z d)) + d - (couplingClock (X i (B a) (Z a)) + a)
      by ring, ← h]
  refine (intervalIntegral.abs_integral_le_integral_abs S.ordered).trans
    (intervalIntegral.integral_mono_on S.ordered (hc.abs.intervalIntegrable_of_Icc S.ordered)
      (hg.intervalIntegrable_of_Icc S.ordered) ?_)
  intro t ht
  exact residual_bound S.positive (S.variance_pos t ht) (S.large t ht)
    (S.small t ht) S.bound (S.kinetic_bound t ht)

private theorem clock_ordered {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    |couplingClock x - couplingClock y| ≤ |x-y| := by
  have hy' := zero_lt_one.trans_le hy
  have hx' := hy'.trans_le hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx' hy')
  rw [Real.log_div hx'.ne' hy'.ne', div_sub_one hy'.ne'] at hlog
  have hu := hlog.trans (div_le_self (sub_nonneg.mpr hxy) hy)
  have hl := Real.log_le_log hy' hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le]
  unfold couplingClock
  constructor <;> linarith only [hu, hl]

theorem clock_lipschitz {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |couplingClock x - couplingClock y| ≤ |x-y| := by
  rcases le_total y x with h | h
  · exact clock_ordered hy h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact clock_ordered hx h

/-- Return to the determinant coordinates Y at both ends. Only endpoint
comparisons are required. No derivative estimate for Y is used. -/
theorem Segment.clockint_Y (S : Segment i C a d B Z E F) {Ya Yd : ℝ}
    (hYa : 1 ≤ Ya) (hYd : 1 ≤ Yd) :
    |couplingClock Yd - couplingClock Ya + (d-a)| ≤
      |Yd-X i (B d) (Z d)| + |Ya-X i (B a) (Z a)| +
        ∫ t in a..d, 3*(C*B t)^2 + |betaError i (E t) (F t)| := by
  have hd := clock_lipschitz hYd (S.large d (right_mem_Icc.mpr S.ordered))
  have ha := clock_lipschitz hYa (S.large a (left_mem_Icc.mpr S.ordered))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp S.clockint, abs_le.mp hd, abs_le.mp ha]

/-- On a logarithmic interval of length at most K n, a uniformly
O(n^(-5/4)) beta error costs O(n^(-1/4)). The remaining, possibly
nonuniform error is kept under its own integral. -/
theorem Segment.integrated_rate (S : Segment i C a d B Z E F) {n K : ℝ}
    (hn : 0 < n) (hK : 0 < K) (hlen : d-a ≤ K*n)
    (hB : ∀ t ∈ Icc a d, B t ≤ K/n)
    {R : ℝ → ℝ} (hR : IntervalIntegrable R volume a d)
    (hE : ∀ t ∈ Icc a d, |betaError i (E t) (F t)| ≤ K*n^(-(5/4) : ℝ) + R t) :
    (∫ t in a..d, 3*(C*B t)^2 + |betaError i (E t) (F t)|) ≤
      3*C^2*K^3/n + K^2*n^(-(1/4) : ℝ) + ∫ t in a..d, R t := by
  let M := 3*(C*(K/n))^2 + K*n^(-(5/4) : ℝ)
  have hc : 0 < C := (mul_pos (by norm_num) S.positive).trans_le S.bound
  have hcB := HasDerivAt.continuousOn S.variance_deriv
  have hg : ContinuousOn (fun t => 3*(C*B t)^2 + |betaError i (E t) (F t)|) (Icc a d) :=
    (continuousOn_const.mul ((continuousOn_const.mul hcB).pow 2)).add S.continuous_error.abs
  have hm : IntervalIntegrable (fun _ => M) volume a d := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on S.ordered
    (hg.intervalIntegrable_of_Icc S.ordered) (hm.add hR) ?_).trans ?_
  · intro t ht
    have hs := pow_le_pow_left₀ (mul_nonneg hc.le (S.variance_pos t ht).le)
      (mul_le_mul_of_nonneg_left (hB t ht) hc.le) 2
    unfold M
    linarith only [hs, hE t ht]
  · rw [intervalIntegral.integral_add hm hR, intervalIntegral.integral_const, smul_eq_mul]
    refine add_le_add (le_trans (mul_le_mul_of_nonneg_right hlen
      (show 0 ≤ M by unfold M; positivity)) ?_) le_rfl
    have hp : n * n^(-(5/4) : ℝ) = n^(-(1/4) : ℝ) := by
      rw [show (-(1/4) : ℝ) = 1+(-(5/4)) by norm_num, Real.rpow_add hn, Real.rpow_one]
    rw [← hp]
    unfold M
    apply le_of_eq
    field_simp
    ring

/-- Finite part from the initial variance and the kinetic trace. -/
def finitePart (D A : ℝ) : ℝ := 5/8 - A/D

theorem finitePart_offset {j : ℝ} (hi : 0 < i) (hj : 0 < j) :
    4*(i/j)/(8*i/j) + 2*(i/2)/(8*i) = 5/8 := by
  field_simp
  ring

/-- Exact reciprocal expansion for the lower endpoint in (lowb).
D denotes d(Q), A denotes B_φ(Q), and ℓ denotes the logarithm of s₀/ε.
Here 4 I_a = D/2, and the kinetic trace contributes 1/8. -/
theorem lower_expansion {q D A ℓ U b₀ : ℝ} (hq : 0 < q) (hD : 0 < D)
    (hU : U = D*ℓ + A - D/2 + e) (hsmall : 0 < 1+q*U)
    (hlow : b₀ = q+q^2*U) :
    1/(D*b₀) + 1/8 - (1/(D*q) - ℓ + finitePart D A) =
      q*U^2/(D*(1+q*U)) - e/D := by
  rw [show b₀ = q*(1+q*U) by rw [hlow]; ring,
    show e = U-(D*ℓ+A-D/2) by rw [hU]; ring]
  unfold finitePart
  field_simp
  ring

private theorem log_ordered {x y r : ℝ} (hr : 0 < r) (hy : r ≤ y) (h : y ≤ x) :
    |Real.log x - Real.log y| ≤ |x-y|/r := by
  have hy' := hr.trans_le hy
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy' h)),
    abs_of_nonneg (sub_nonneg.mpr h), ← Real.log_div (hy'.trans_le h).ne' hy'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hy'.trans_le h) hy')).trans ?_
  rw [div_sub_one hy'.ne']
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) hr hy

theorem clock_log_bound {x y r : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y|/r := by
  rcases le_total y x with h | h
  · exact log_ordered hr hy h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact log_ordered hr hx h

/-- Finite-part clock identity with a bound on each contribution to the error.
The initial variance input may include a nonzero remainder e. The error in
the determinant expansion is charged only at the two endpoints. -/
theorem Segment.clockid (S : Segment i C a d B Z E F)
    {Ya Yd q D A L U b₀ r : ℝ} (hYa : 1 ≤ Ya) (hYd : 1 ≤ Yd)
    (hq : 0 < q) (hD : 0 < D) (hU : U = D*(a+L) + A - D/2 + e)
    (hsmall : 0 < 1+q*U) (hlow : b₀ = q+q^2*U)
    (hr : 0 < r) (hra : r ≤ Ya) (hry : r ≤ 1/(D*q)) :
    |couplingClock Yd + d - (couplingClock (1/(D*q)) - L + finitePart D A)| ≤
      (|Yd-X i (B d) (Z d)| + |Ya-X i (B a) (Z a)| +
        ∫ t in a..d, 3*(C*B t)^2 + |betaError i (E t) (F t)|) +
      |Ya-(1/(D*b₀) + 1/8)| + |q*U^2/(D*(1+q*U)) - e/D| +
      (21/32)*(|Ya-1/(D*q)|/r) := by
  have hinit := lower_expansion hq hD hU hsmall hlow
  have hlog := clock_log_bound hr hra hry
  have hc := S.clockint_Y hYa hYd
  have h₁ := abs_le.mp (le_refl |Ya-(1/(D*b₀) + 1/8)|)
  have h₂ := abs_le.mp (le_refl |q*U^2/(D*(1+q*U)) - e/D|)
  unfold couplingClock at hc ⊢
  rw [abs_le]
  constructor <;> linarith only [hinit, abs_le.mp hlog, abs_le.mp hc, h₁, h₂]

end Critical.TwoLoop
