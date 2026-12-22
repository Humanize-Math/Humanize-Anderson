import FixedMass.NonlinearBernsteinRates
import FixedMass.NonlinearGeometricFiniteTail
import FixedMass.RareMarkedRegionalRate

/-! The two cell estimates in the fixed-cost selection argument.
Products have a Bernstein tail with maximal weight of order r².
Marked increments have a sub-Gaussian tail with total squared
weight of order r⁴. -/
noncomputable section
namespace Critical.Shield.Alarm.Increment
open FixedMass MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {X : Z → ℝ} {K L r J : ℝ} {p : ℕ}

def count (r : ℝ) := (1+|Real.log r|)^4

def small (L : ℝ) (p : ℕ) := 1/Real.sqrt L * (1+Real.log L)^p

def fee (C L r : ℝ) (p : ℕ) := C*(count r*(small L p+r^2)+r^3)

theorem one_count (r : ℝ) : 1 ≤ count r :=
  one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))

theorem small_nonneg (hL : 1 ≤ L) (p : ℕ) : 0 ≤ small L p := by
  have := Real.log_nonneg hL
  unfold small
  positivity

theorem fee_mono (hL : 1 ≤ L) (hr : 0 < r) (p : ℕ) {A B : ℝ} (h : A ≤ B) :
    fee A L r p ≤ fee B L r p :=
  mul_le_mul_of_nonneg_right h (add_nonneg (mul_nonneg (zero_le_one.trans (one_count r))
    (add_nonneg (small_nonneg hL p) (sq_nonneg _))) (pow_nonneg hr.le _))

structure Ordinary (μ : Measure Z) (X : Z → ℝ) (L r K : ℝ) (p : ℕ) where
  C : Type
  I : C → Type
  [colors : Fintype C]
  [cells : ∀ c, Fintype (I c)]
  palette : (Fintype.card C:ℝ) ≤ K*count r
  Y : ∀ c, I c → Z → ℝ
  measurable : ∀ c i, Measurable (Y c i)
  independent : ∀ c, iIndepFun (Y c) μ
  finite : ∀ c i (k : ℕ), Integrable (fun z => |Y c i z|^k) μ
  moments : ∀ c i (k : ℕ),
    (∫ z, |Y c i z|^k ∂μ) ≤ (K*(1+Real.log L)^p/L+(K/L)*k)^k
  w : ∀ c, I c → ℝ
  size : ∀ c i, |w c i| ≤ K
  squares : ∀ c, r^4*(∑ i, w c i^2) ≤ K
  localize : ∀ᵐ z ∂μ,
    |X z-∑ c, ∑ i, r^2*w c i*(Y c i z-∫ t, Y c i t ∂μ)| ≤ K*r^3

def first (K J : ℝ) := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*(16*Real.exp 5))*
  K*Real.sqrt (K*(J+1))
def second (K J : ℝ) := 8*(16*Real.exp 5)*K*K*(J+1)
def ordinary (K J : ℝ) := K*(first K J+second K J)+K

theorem ordinary_nn (hk : 0 < K) (hj : 0 < J) : 0 ≤ ordinary K J := by
  unfold ordinary first second
  positivity

theorem Ordinary.tail (a : Ordinary μ X L r K p) (hk : 0 < K) (hj : 0 < J)
    (hl : 1 ≤ L) (hr : 0 < r) (hc : K*count r ≤ Real.exp L) :
    μ.real {z | fee (ordinary K J) L r p < |X z|} ≤ 4*Real.exp (-(J*L)) := by
  letI := a.colors
  letI := a.cells
  have ht := measure_nonlinearLocalApprox_single_increment_le X a.Y a.measurable
    a.independent p hk.le hk le_rfl hk.le hk hr hl zero_lt_one hj
    (by simpa only [one_pow,mul_one] using a.palette.trans hc) a.finite a.moments
    a.w a.size a.squares a.localize
  simp only [one_pow,mul_one] at ht
  apply le_trans _ ht
  refine measureReal_mono ?_
  intro z hz
  change (Fintype.card a.C:ℝ) *
    (first K J*(1/Real.sqrt L)*(1+Real.log L)^p + second K J*r^2) + K*r^3 < |X z|
  have hs := small_nonneg hl p
  have hf : 0 ≤ first K J := by unfold first; positivity
  have hg : 0 ≤ second K J := by unfold second; positivity
  have hq := zero_le_one.trans (one_count r)
  have he : first K J * small L p + second K J*r^2 ≤
      (first K J+second K J)*(small L p+r^2) := by
    nlinarith only [mul_nonneg hf (sq_nonneg r),mul_nonneg hg hs]
  rw [mul_assoc (first K J)]
  refine lt_of_le_of_lt (add_le_add (mul_le_mul a.palette he (by
    change 0 ≤ first K J * small L p + second K J*r^2
    positivity) (mul_nonneg hk.le hq)) le_rfl) ?_
  refine lt_of_le_of_lt ?_ hz
  change _ ≤ fee (ordinary K J) L r p
  rw [fee,ordinary,mul_add _ (count r*_) (r^3)]
  exact add_le_add (le_trans (le_of_eq (by ring :
    K*count r*((first K J+second K J)*(small L p+r^2)) =
      K*(first K J+second K J)*(count r*(small L p+r^2))))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk.le) (by positivity)))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end Critical.Shield.Alarm.Increment

