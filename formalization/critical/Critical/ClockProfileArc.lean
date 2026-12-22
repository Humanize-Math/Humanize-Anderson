import Critical.ClockProfile

/-! A smooth interval of the two-loop flow constructed before normalising
the kinetic term. The reciprocal is controlled by the original variance
bound and the kinetic estimate. -/
noncomputable section
namespace Critical.TwoLoop.Profile
open Set
set_option maxHeartbeats 420000

variable {i C N K b z l r ω a d : ℝ}

theorem Control.shrink (h : Control i C N K) (hb : b ≤ C/N) : 4*C*b ≤ 1 := by
  have hc : 0 < C := zero_lt_one.trans_le h.unit
  have hn : 0 < N := lt_of_lt_of_le (by positivity) h.large
  have he := (le_div_iff₀ hn).mp hb
  apply le_of_mul_le_mul_right _ hn
  linarith only [mul_le_mul_of_nonneg_left he hc.le,h.large]

theorem Control.small (h : Control i C N K) (hb : 0 < b)
    (hu : b ≤ C/N) (hz : |z| ≤ C) : 1/2 ≤ 1 + 2*b*z := by
  have he := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hb.le
  linarith only [he,h.shrink hu]

theorem Control.clock (h : Control i C N K) (hb : 0 < b)
    (hu : b ≤ C/N) (hz : |z| ≤ C) : 1 ≤ X i b z := by
  have hi := h.positive
  apply le_of_mul_le_mul_left _ (show 0 < 8*i*b by positivity)
  rw [X_mul hi hb]
  linarith only [h.small hb hu hz,h.shrink hu,mul_le_mul_of_nonneg_right h.bound hb.le]

structure Branch (i C N l r ω a d : ℝ) where
  B : ℝ → ℝ
  T : ℝ → ℝ
  J : ℝ → ℝ
  α : ℝ → ℝ
  U : ℝ → ℝ
  P : ℝ → ℝ
  ordered : a ≤ d
  pos : ∀ t ∈ Icc a d, 0 < B t
  bound : ∀ t ∈ Icc a d, B t ≤ C/N
  trace : ∀ t ∈ Icc a d, |T t| ≤ C * B t
  covariance : ∀ t ∈ Icc a d, HasDerivAt B ((B t)^2 * (J t+8*α t)) t
  kinetic : ∀ t ∈ Icc a d, HasDerivAt T (B t*(U t + B t*P t)) t
  contJ : ContinuousOn J (Icc a d)
  contα : ContinuousOn α (Icc a d)
  contU : ContinuousOn U (Icc a d)
  contP : ContinuousOn P (Icc a d)
  fit : ∀ t ∈ Icc a d, Fits i C (B t) (T t/B t) (price (B t) ω l r t)
    (J t) (α t) (U t) (P t)

namespace Branch
variable (p : Branch i C N l r ω a d)

def Z (t : ℝ) := p.T t/p.B t
def E (t : ℝ) := var i (p.B t) (p.Z t) (p.J t) (p.α t)
def F (t : ℝ) := kin i (p.B t) (p.Z t) (p.J t) (p.α t) (p.U t) (p.P t)

theorem trace_bound (t : ℝ) (ht : t ∈ Icc a d) : |p.Z t| ≤ C := by
  rw [Z,abs_div,abs_of_pos (p.pos t ht),div_le_iff₀ (p.pos t ht)]
  exact p.trace t ht

theorem var_diff (t : ℝ) (ht : t ∈ Icc a d) :
    HasDerivAt p.B ((p.B t)^2*(8*i+p.B t*integratedVariance i (p.Z t)+p.E t)) t := by
  convert p.covariance t ht using 1
  unfold E var
  ring

theorem kin_diff (t : ℝ) (ht : t ∈ Icc a d) :
    HasDerivAt p.Z (p.B t*integratedKinetic i (p.Z t)+p.F t) t := by
  have hb := p.pos t ht
  convert (p.kinetic t ht).div (p.covariance t ht) hb.ne' using 1
  unfold F kin Z
  field_simp
  ring

theorem continuous_error (hi : 0 < i) :
    ContinuousOn (fun t => betaError i (p.E t) (p.F t)) (Icc a d) := by
  have hB : ContinuousOn p.B (Icc a d) :=
    fun t ht => (p.covariance t ht).continuousAt.continuousWithinAt
  have hZ : ContinuousOn p.Z (Icc a d) :=
    fun t ht => (p.kin_diff t ht).continuousAt.continuousWithinAt
  have hJ := p.contJ
  have hα := p.contα
  have hU := p.contU
  have hP := p.contP
  unfold betaError E F var kin
  simp only [variance_eq hi,integratedKinetic_eq,kinetic_eq]
  fun_prop

def arc (h : Control i C N K) : Arc :=
  ⟨i,C,a,d,p.B,p.Z,p.E,p.F,h.positive,h.bound,p.ordered,p.pos,
    fun t ht => h.clock (p.pos t ht) (p.bound t ht) (p.trace_bound t ht),
    fun t ht => h.small (p.pos t ht) (p.bound t ht) (p.trace_bound t ht),
    p.trace_bound,p.var_diff,p.kin_diff,p.continuous_error h.positive⟩

theorem errors (h : Control i C N K) (hw : 0 < ω) (t : ℝ) (ht : t ∈ Icc a d) :
    |p.E t| ≤ 4*i*(K*price (p.B t) ω l r t) ∧
    |p.F t| ≤ 2*i*(K*price (p.B t) ω l r t) := by
  have hb := p.pos t ht
  have hu : p.B t ≤ 1 := by
    linarith only [hb,h.shrink (p.bound t ht),mul_le_mul_of_nonneg_right h.unit hb.le]
  have hp := price_ge hb hu hw l r t
  have hx := (sq_nonneg _).trans hp
  have hf := p.fit t ht
  rw [← mul_assoc,← mul_assoc (2*i)]
  exact ⟨hf.variance.trans (mul_le_mul_of_nonneg_right h.first hx),
    (hf.kinetic h (p.trace_bound t ht) hb hu hp).trans
      (mul_le_mul_of_nonneg_right h.second hx)⟩
end Branch
end Critical.TwoLoop.Profile
