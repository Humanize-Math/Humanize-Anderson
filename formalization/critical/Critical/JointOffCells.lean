import Critical.JointOffPlate
import FixedMass.NonlinearBernsteinRates
import FixedMass.NonlinearGeometricFiniteTail
import FixedMass.NonlinearScheduleLimits

/-! A single weak test in the exponential selection argument.
Only cells in the same colour must use independent noise. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Filter ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

structure Colored (μ : Measure Z) (L q C : ℝ) (k : ℕ) (X : Z → ℝ) where
  colors : ℕ
  count : (colors:ℝ) ≤ C*(1+|Real.log q|)^4
  size : Fin colors → ℕ
  cell : ∀ i, Fin (size i) → Z → ℝ
  measurable : ∀ i j, Measurable (cell i j)
  indep : ∀ i, iIndepFun (cell i) μ
  pow : ∀ i j (p : ℕ), Integrable (fun z => |cell i j z|^p) μ
  mom : ∀ i j (p : ℕ), (∫ z, |cell i j z|^p ∂μ) ≤
    (C*(1+Real.log L)^k/L+(C/L)*p)^p
  w : ∀ i, Fin (size i) → ℝ
  weight : ∀ i j, |w i j| ≤ C
  quadratic : ∀ i, q^4*(∑ j, w i j ^ 2) ≤ C
  localized : ∀ᵐ z ∂μ,
    |X z - ∑ i, ∑ j, q^2*w i j*(cell i j z - ∫ v, cell i j v ∂μ)| ≤ C*q^3

theorem poly_budget (A : ℝ) (k : ℕ) : ∀ᶠ L : ℝ in atTop, A*L^k ≤ Real.exp L := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) 1 zero_lt_one).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with L hL
  apply (div_le_one (Real.exp_pos _)).mp
  simpa only [Real.rpow_natCast,neg_mul,one_mul,Real.exp_neg,mul_assoc,div_eq_mul_inv] using hL

namespace Colored

def first (C J : ℝ) : ℝ :=
  (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*(16*Real.exp 5))*C*Real.sqrt (C*(J+1))

def last (C J : ℝ) : ℝ := 8*(16*Real.exp 5)*C*C*(J+1)

def coeff (C J : ℝ) : ℝ := C*(first C J + last C J)+C

theorem coeff_pos {C J : ℝ} (hc : 0 < C) (hj : 0 < J) : 0 < coeff C J := by
  unfold coeff first last
  positivity

private theorem threshold {C J q n T L : ℝ} (hc : 0 < C) (hj : 0 < J)
    (hq : 0 < q) (ht : 0 ≤ T) (hn : n ≤ C*(1+|Real.log q|)^4) :
    n*(first C J*(1/Real.sqrt L)*T + last C J*1^2*q^2) + C*q^3 ≤
      nonlinearIncrementThreshold (coeff C J) T L 1 q := by
  have ha : 0 ≤ first C J := by unfold first; positivity
  have hb : 0 ≤ last C J := by unfold last; positivity
  have h₁ : C*first C J ≤ coeff C J := by unfold coeff; nlinarith
  have h₂ : C*last C J ≤ coeff C J := by unfold coeff; nlinarith
  have h₃ : C ≤ coeff C J := by unfold coeff; exact le_add_of_nonneg_left (by positivity)
  have f := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (1+|Real.log q|)^4*(1/Real.sqrt L)*T by positivity)
  have g := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (1+|Real.log q|)^4*q^2 by positivity)
  have h := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ q^3)
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ first C J*(1/Real.sqrt L)*T + last C J*1^2*q^2)) _).trans ?_
  unfold nonlinearIncrementThreshold
  rw [Real.log_one,abs_zero,add_zero]
  linarith only [f,g,h]

theorem bound {C J : ℝ} (hc : 0 < C) (hj : 0 < J) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {q : ℝ}, 0 < q → 1+|Real.log q| ≤ C*(1+Real.log L) →
      ∀ {X : Z → ℝ}, Colored μ L q C k X →
      μ.real {z | nonlinearIncrementThreshold (coeff C J) ((1+Real.log L)^k) L 1 q < |X z|} ≤
        4*Real.exp (-(J*L)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), poly_budget (C^5) 4] with L hL hp
  intro q hq hlog X a
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hl := Real.log_nonneg hL
  have hl' : 1+Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL₀]
  have hcount : (Fintype.card (Fin a.colors):ℝ) ≤ Real.exp (L*1^2) := by
    rw [Fintype.card_fin,one_pow,mul_one]
    refine a.count.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hlog.trans (mul_le_mul_of_nonneg_left hl' hc.le)) 4)
      hc.le).trans (le_trans ?_ hp))
    exact le_of_eq (by ring)
  have h := measure_nonlinearLocalApprox_single_increment_le X a.cell a.measurable
    a.indep k hc.le hc le_rfl hc.le hc hq hL zero_lt_one hj hcount a.pow a.mom a.w
    a.weight a.quadratic a.localized
  simp only [one_pow,mul_one,Fintype.card_fin] at h
  refine (measureReal_mono ?_).trans h
  intro z hz
  exact lt_of_le_of_lt (by simpa only [one_pow,mul_one] using
    (threshold (L := L) hc hj hq (by positivity : 0 ≤ (1+Real.log L)^k) a.count)) hz

end Colored
end Critical.Shield.Alarm.OffBall

