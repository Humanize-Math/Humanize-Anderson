import Critical.JointCellMoment

/-! A common square-root moment scale for the endpoints. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


namespace Scale
variable {N : ℝ}

def price (N : ℝ) (p : ℕ) := Real.sqrt (scalar 1 N 8 p)

theorem scalar_eq (N : ℝ) (p : ℕ) (D : ℝ) :
    scalar D N 8 p = D*scalar 1 N 8 p := by
  unfold scalar
  ring

theorem scalar_nonneg (hn : 1 ≤ N) (p : ℕ) : 0 ≤ scalar 1 N 8 p := by
  have := Real.log_nonneg hn
  have := zero_lt_one.trans_le hn
  unfold scalar
  positivity

theorem pos (hn : 1 ≤ N) (p : ℕ) : 0 < price N p := by
  have hl := Real.log_nonneg hn
  have hN := zero_lt_one.trans_le hn
  unfold price scalar
  positivity

theorem price_sq (hn : 1 ≤ N) (p : ℕ) : price N p ^ 2 = scalar 1 N 8 p :=
  Real.sq_sqrt (scalar_nonneg hn p)

theorem sqrt_ratio (hn : 1 ≤ N) (p : ℕ) :
    Real.sqrt p/Real.sqrt N ≤ price N p := by
  rw [← Real.sqrt_div (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hl := Real.log_nonneg hn
  have hN := zero_lt_one.trans_le hn
  unfold scalar
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

theorem start {f : ℝ} (hf : 0 < f) (hn : 1 ≤ N) (p : ℕ) :
    roughThreshold f N 4 ≤ f*price N p := by
  have h := zero_lt_one.trans_le hn
  have hp := pos hn p
  apply le_of_sq_le_sq _ (by positivity)
  have he : roughThreshold f N 4 = f*(1+Real.log N)^4/Real.sqrt N := by
    unfold roughThreshold
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg h.le,← Real.sqrt_eq_rpow]
    ring
  rw [he,mul_pow,price_sq hn,div_pow,mul_pow,Real.sq_sqrt h.le]
  unfold scalar
  have h' : 0 ≤ f^2*((1/N)*p) := by positivity
  rw [mul_add]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) h'

theorem linear {f : ℝ} (hf : 0 < f) (hn : 1 ≤ N) (p : ℕ) (hA : 0 ≤ A) :
    roughThreshold f N 4 + A*Real.sqrt p/Real.sqrt N ≤ (f+A)*price N p := by
  rw [add_mul,mul_div_assoc]
  exact add_le_add (start hf hn p) (mul_le_mul_of_nonneg_left (sqrt_ratio hn p) hA)

theorem double (hn : 1 ≤ N) (p : ℕ) : price N (2*p) ≤ 2*price N p := by
  have hp := pos hn p
  apply le_of_sq_le_sq _ (by positivity)
  rw [price_sq hn,mul_pow,price_sq hn]
  unfold scalar
  push_cast
  have hN := zero_lt_one.trans_le hn
  have := Real.log_nonneg hn
  simp only [one_mul,← mul_assoc]
  linarith only [show 0 ≤ (1+Real.log N)^8/N by positivity,
    show 0 ≤ (1/N)*p by positivity]

theorem quadratic (hn : 1 ≤ N) (p : ℕ) (hD : 0 ≤ D) :
    D*price N (2*(2*p))*price N (2*p) ≤ scalar (8*D) N 8 p := by
  have hp := pos hn p
  have hp' := pos hn (2*p)
  have he : price N (2*(2*p)) ≤ 4*price N p := by
    linarith only [double hn p,double hn (2*p)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he hD) (double hn p)
    hp'.le (by positivity)).trans_eq ?_
  rw [scalar_eq,← price_sq hn]
  ring

theorem small (hn : 1 ≤ N) (p : ℕ) (hp : price N p ≤ 1) (hD : 0 ≤ D) :
    scalar D N 8 p ≤ D*price N p := by
  rw [scalar_eq,← price_sq hn,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pos hn p).le hp) hD

end Scale

end Critical.Shield.Alarm.OffBall.Source.Arc
