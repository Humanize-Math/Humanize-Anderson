import Critical.Secant

/-!
§8. A piecewise solution of the scalar covariance equation together
with its linearization. Every arc has its own one-sided values at both
endpoints. The value in row n is the value after the final change.
A change at the initial time may use a zero length arc.
-/
noncomputable section
namespace Critical.LinearFlow
open Set MeasureTheory
set_option maxHeartbeats 420000

structure Path where
  n : ℕ
  time : ℕ → ℝ
  b : ℕ → ℝ → ℝ
  v : ℕ → ℝ → ℝ
  R : ℕ → ℝ → ℝ
  S : ℕ → ℝ → ℝ
  q : ℝ
  d : ℝ
  e : ℝ
  B : ℝ
  positive : 0 < q
  drift : 0 < d
  large : 0 < B
  order : ∀ j < n, time j ≤ time (j+1)
  last : 0 < b n (time n)
  variance : ∀ j < n, ∀ t ∈ Icc (time j) (time (j+1)), 0 < b j t ∧ b j t ≤ B
  regular : ∀ j < n, ContinuousOn (R j) (Icc (time j) (time (j+1))) ∧
    ContinuousOn (S j) (Icc (time j) (time (j+1)))
  ordinary : ∀ j < n, ∀ t ∈ Icc (time j) (time (j+1)),
    HasDerivAt (b j) (d*(b j t)^2 + R j t) t
  tangent : ∀ j < n, ∀ t ∈ Icc (time j) (time (j+1)),
    HasDerivAt (v j) (2*d*b j t*v j t + e*(b j t)^2 + S j t) t

namespace Path
variable (p : Path)

def X (j : ℕ) := p.b j (p.time j)
def V (j : ℕ) := p.v j (p.time j)
def step (j : ℕ) := p.time (j+1)-p.time j
def smooth (j : ℕ) :=
  ∫ t in p.time j..p.time (j+1), |p.R j t| + |p.S j t|
def jump (j : ℕ) :=
  |p.X (j+1) - p.b j (p.time (j+1))| + |p.V (j+1) - p.v j (p.time (j+1))|
def cost (j : ℕ) := p.smooth j + p.jump j
def error (k : ℕ) := ∑ j ∈ Finset.range k, p.cost j
def elapsed (k : ℕ) := p.time k - p.time 0

theorem positive_X {j : ℕ} (hj : j ≤ p.n) : 0 < p.X j := by
  rcases hj.eq_or_lt with rfl | hj
  · exact p.last
  · exact (p.variance j hj _ (left_mem_Icc.mpr (p.order j hj))).1

theorem mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.n) : p.time i ≤ p.time j := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (p.order j hj)

theorem integrable {j : ℕ} (hj : j < p.n) :
    IntervalIntegrable (fun t => |p.R j t| + |p.S j t|) volume (p.time j) (p.time (j+1)) :=
  ((p.regular j hj).1.abs.add (p.regular j hj).2.abs).intervalIntegrable_of_Icc (p.order j hj)

theorem smooth_nonneg {j : ℕ} (hj : j < p.n) : 0 ≤ p.smooth j := by
  exact intervalIntegral.integral_nonneg (p.order j hj) (fun _ _ => by positivity)

theorem cost_nonneg {j : ℕ} (hj : j < p.n) : 0 ≤ p.cost j :=
  add_nonneg (p.smooth_nonneg hj) (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem error_mono {i j : ℕ} (hi : i ≤ j) (hj : j ≤ p.n) : p.error i ≤ p.error j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
    (fun _ hk _ => p.cost_nonneg ((Finset.mem_range.mp hk).trans_le hj))

theorem error_nonneg {i : ℕ} (hi : i ≤ p.n) : 0 ≤ p.error i :=
  Finset.sum_nonneg fun _ hk => p.cost_nonneg ((Finset.mem_range.mp hk).trans_le hi)

theorem partial_error {j : ℕ} (hj : j < p.n) {t : ℝ}
    (ht : t ∈ Icc (p.time j) (p.time (j+1))) :
    (∫ s in p.time j..t, |p.S j s|) ≤ p.smooth j := by
  have hc := (p.regular j hj).2.abs
  have h₁ := (hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have h₂ := (hc.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) ht.2
  have hz : 0 ≤ ∫ s in t..p.time (j+1), |p.S j s| :=
    intervalIntegral.integral_nonneg ht.2 (fun _ _ => abs_nonneg _)
  have he := (le_add_of_nonneg_right hz :
    (∫ s in p.time j..t, |p.S j s|) ≤ _ + _)
  rw [intervalIntegral.integral_add_adjacent_intervals h₁ h₂] at he
  exact he.trans (intervalIntegral.integral_mono_on (p.order j hj)
    (hc.intervalIntegrable_of_Icc (p.order j hj)) (p.integrable hj)
    (fun _ _ => le_add_of_nonneg_left (abs_nonneg _)))

end Path
end Critical.LinearFlow
