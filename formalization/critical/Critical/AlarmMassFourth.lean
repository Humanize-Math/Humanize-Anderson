import Mathlib.Probability.Variance

/-! A fourth moment at each cell controls a square of its pairing
with a weighted sum of the other cells. No joint higher moments or
independence between the local charges are required. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory

set_option maxHeartbeats 620000

variable {Z I : Type} [MeasurableSpace Z] {μ : Measure Z} [Fintype I]

private theorem weighted_square (c f : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i*f i)^2 ≤ (∑ i, c i)*(∑ i, c i*(f i)^2) := by
  calc
    _ ≤ ∑ i, ∑ j, (c i*(f i)^2 * c j + c i*(c j*(f j)^2))/2 := by
      rw [sq,Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      linarith only [mul_nonneg (mul_nonneg (hc i) (hc j)) (sq_nonneg (f i-f j))]
    _ = _ := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      ring

theorem fourth_pair {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    {Y : I → Z → ℝ} {M C : ℝ}
    (hi : ∀ i, Integrable (fun z => (Y i z)^4) μ)
    (hm : ∀ i, (∫ z, (Y i z)^4 ∂μ) ≤ M)
    (i : I) {F : Z → ℝ} (hf : Integrable (fun z => F z^2) μ)
    (hb : ∀ z, |F z| ≤ C * Y i z * ∑ j, c j*Y j z) :
    (∫ z, (F z)^2 ∂μ) ≤ C^2 * (∑ j, c j)^2 * M := by
  let A (j) (z : Z) := c j * (((Y i z)^4+(Y j z)^4)/2)
  have ha (j) : Integrable (A j) μ :=
    (((hi i).add (hi j)).div_const _).const_mul _
  have he (j) : (∫ z, A j z ∂μ) ≤ c j*M := by
    unfold A
    rw [integral_const_mul,integral_div,integral_add (hi i) (hi j)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm i,hm j]) (hc j)
  let d := ∑ j, c j
  have hd : 0 ≤ d := Finset.sum_nonneg fun j _ => hc j
  have hp (z) : (F z)^2 ≤ C^2*d*∑ j, A j z := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    rw [sq_abs,mul_pow,mul_pow] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (weighted_square c (fun j => Y j z) hc) (by positivity)).trans ?_)
    change C^2*(Y i z)^2*(d * ∑ j, c j*(Y j z)^2) ≤ _
    rw [show C^2*(Y i z)^2*(d * ∑ j, c j*(Y j z)^2) =
      C^2*d*((Y i z)^2*∑ j, c j*(Y j z)^2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold A
    linarith only [mul_nonneg (hc j) (sq_nonneg ((Y i z)^2-(Y j z)^2))]
  have hh : (∫ z, F z^2 ∂μ) ≤ ∫ z, C^2*d*∑ j, A j z ∂μ :=
    integral_mono hf ((integrable_finset_sum _ (fun j _ => ha j)).const_mul _) hp
  rw [integral_const_mul,integral_finset_sum _ (fun j _ => ha j)] at hh
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
  rw [← Finset.sum_mul] at h
  refine hh.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C^2*d)).trans_eq ?_)
  unfold d
  ring

end Critical.Shield.Alarm.Mass
