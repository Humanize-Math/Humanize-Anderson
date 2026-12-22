import Critical.Budget
import Critical.NodeScales

/-!
# Activation cost of the scalar comparison at the readout nodes

In the units of d, the squared inverse cell radius contributes d²/w².
Returning the inverse to physical units supplies a second d². We retain
both powers while summing the activation probabilities of §5, since the
normalization of §14 later consumes all four powers of d.
-/
noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory Finset
set_option maxHeartbeats 650000

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget}

/-- Fixed constants, independent of the observation index, the two
nodes, the cutoff inside its dyadic block and the scale being inserted. -/
structure Activation {c : ℝ} {s : Schedule c} (r : Rates s.budget) where
  C : ℝ
  p : ℝ
  K : ℝ
  nonneg : 0 ≤ C
  lower : 1 ≤ r.B
  margin : r.η + 10*s.ι < s.β/10
  exception : 4*s.β + r.η < K

/-- The radius and the raw one-ball probability before spending two
derivatives. The O(1) radius defect is allowed the same slack as in
`Critical.Budget.activation_radius`. -/
structure ActiveRadius (β N : ℝ) where
  n : ℝ
  L : ℝ
  x : ℝ
  t : ℝ
  w : ℝ
  p : ℝ
  block : N ≤ n ∧ n ≤ 2*N+1
  length : 0 ≤ L ∧ L ≤ n+1
  defect : |x| ≤ 2*β/1000
  radius : 0 < w ∧ w ≤ Real.exp (-β*N)
  location : Real.log (1/w) - β*N/20 ≤ L*(1-t)
  probability : 0 ≤ p ∧ p ≤ 1
  activation : p ≤ Real.exp (-(8/3)*(49/50)*L*(1+x-t))

theorem ActiveRadius.weighted {β N : ℝ} (a : ActiveRadius β N) (hβ : 0 < β) (hN : 4 ≤ N) :
    (a.w^2)⁻¹ * a.p ≤ Real.exp (-(β/10)*N) := by
  have h := Critical.Budget.activation_radius hN a.block.2 a.length.1 a.length.2
    hβ (le_refl β) a.defect a.radius.1 a.radius.2 a.location a.probability.1 a.activation
  have hp : a.p ≤ a.p ^ (19/20 : ℝ) :=
    Real.self_le_rpow_of_le_one a.probability.1 a.probability.2 (by norm_num)
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (a.w^2)⁻¹)).trans
    (h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left a.block.1
      (neg_nonpos.mpr (by positivity)))))

namespace Activation

def coefficient (b : Activation r) (i : ℕ) :=
  b.C * (scale i)^b.p * ((s.z i)^10)⁻¹ * (s.d i)^4

theorem coefficient_nonneg (b : Activation r) (i : ℕ) : 0 ≤ b.coefficient i := by
  have := b.nonneg
  have := scale_pos i
  unfold coefficient
  positivity

def perLevel (b : Activation r) (i : ℕ) :=
  b.coefficient i * Real.exp (-(s.β/10)*scale i) + Real.exp (-b.K*scale i)

theorem perLevel_nonneg (b : Activation r) (i : ℕ) : 0 ≤ b.perLevel i :=
  add_nonneg (mul_nonneg (b.coefficient_nonneg i) (Real.exp_pos _).le) (Real.exp_pos _).le

private theorem main_eq (b : Activation r) (i : ℕ) :
    b.C * scale i * (b.coefficient i * Real.exp (-(s.β/10)*scale i)) =
      b.C^2 * (scale i)^(b.p+1) * Real.exp ((10*s.ι-4*s.β-s.β/10)*scale i) := by
  rw [coefficient,Schedule.z,Schedule.d,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_neg,Real.rpow_add_one (scale_pos i).ne']
  push_cast
  rw [show (10*s.ι-4*s.β-s.β/10)*scale i =
    -(10*(-s.ι*scale i)) + 4*(-s.β*scale i) + -(s.β/10)*scale i by ring,
    Real.exp_add,Real.exp_add]
  ring

/-- A fixed power, including the number of levels, can be absorbed in
any positive exponential margin. Reserve half the budget for each term. -/
private theorem absorb {a d : ℝ} (ha : a < d) (C p : ℝ) :
    ∀ᶠ i in atTop, C * (scale i)^p * Real.exp (a*scale i) ≤
      (1/2) * Real.exp (d*scale i) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p
    (d-a) (sub_pos.mpr ha)).comp scale_tendsto).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  have h : C * (scale i)^p ≤ (1/2) * Real.exp ((d-a)*scale i) := by
    rw [← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg,← neg_mul]
    simpa only [Function.comp_apply,mul_assoc] using le_of_lt hi
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  ring_nf

theorem total (b : Activation r) :
    ∀ᶠ i in atTop, b.C * scale i * b.perLevel i ≤ r.liftCost i := by
  have ha : 10*s.ι-4*s.β-s.β/10 < -4*s.β-r.η := by linarith only [b.margin]
  have hd : -b.K < -4*s.β-r.η := by linarith only [b.exception]
  filter_upwards [absorb ha (b.C^2) (b.p+1), absorb hd b.C 1] with i hi hj
  rw [Real.rpow_one] at hj
  rw [perLevel,mul_add,b.main_eq,r.lift_eq]
  refine (add_le_add hi hj).trans ?_
  have h := mul_le_mul_of_nonneg_right b.lower (Real.exp_pos ((-4*s.β-r.η)*scale i)).le
  linarith only [h]

end Activation

/-- The scalar comparison data at an index i. Only the single-level
estimate is required, with the original activation probability and the
physical factor d⁴ w⁻². -/
structure ActiveLift {c : ℝ} {s : Schedule c} {r : Rates s.budget}
    {Ω : Type*} [MeasurableSpace Ω] (b : Activation r) (i : ℕ)
    (μ ν : ProbabilityMeasure Ω) (F G : Ω → ℝ) where
  k : ℕ
  cells : ℕ → ℕ
  B : ∀ j, Cells.Mask (cells j) → ℝ
  d : ℕ → ℝ
  first : B 0 (fun _ => false) = ∫ ω, F ω ∂(μ : Measure Ω)
  last : B k (fun _ => false) = ∫ ω, G ω ∂(ν : Measure Ω)
  join : ∀ j < k, B j (fun _ => true) = B (j+1) (fun _ => false)
  level : ∀ j < k, ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (ExtraLift.Level (B j) t (d j))
  count : (k : ℝ) ≤ b.C * scale i
  single : ∀ j < k, ∃ a : ActiveRadius s.β (scale i),
    d j ≤ b.coefficient i * (a.w^2)⁻¹ * a.p + Real.exp (-b.K*scale i)

theorem ActiveLift.sum {b : Activation r} {i : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : ProbabilityMeasure Ω} {F G : Ω → ℝ} (a : ActiveLift b i μ ν F G)
    (hi : 4 ≤ scale i) : ∑ j ∈ range a.k, a.d j ≤ b.C * scale i * b.perLevel i := by
  have h (j : ℕ) (hj : j ∈ range a.k) : a.d j ≤ b.perLevel i := by
    obtain ⟨q,hq⟩ := a.single j (mem_range.mp hj)
    rw [mul_assoc] at hq
    exact hq.trans (add_le_add (mul_le_mul_of_nonneg_left
      (q.weighted (s.positive.trans s.damping) hi) (b.coefficient_nonneg i)) le_rfl)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right a.count (b.perLevel_nonneg i)

/-- A common asymptotic threshold works for every pair of laws, every
pair of nodes and every cutoff in the dyadic block. -/
theorem Activation.eventually (b : Activation r) (Ω : Type*) [MeasurableSpace Ω] :
    ∀ᶠ i in atTop, ∀ {μ ν : ProbabilityMeasure Ω} {F G : Ω → ℝ},
      ActiveLift b i μ ν F G → Nonempty (ExtraLift μ ν F G (r.liftCost i)) := by
  filter_upwards [b.total,scale_tendsto.eventually (eventually_ge_atTop (4:ℝ))] with i h hi
  intro μ ν F G a
  exact ⟨⟨a.k,a.cells,a.B,a.d,a.first,a.last,a.join,a.level,(a.sum hi).trans h⟩⟩

end Critical.Readout
