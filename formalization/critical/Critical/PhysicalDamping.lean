import Critical.Projected
import Critical.DampingTail

/-!
# Removing damping at the physical endpoint

The shifted spectrum is evaluated only outside the clipping and pole
events. The nonnegative majorant is defined on the entire probability
space, using the same projected trace as in the insertion estimates.
-/

noncomputable section
namespace Critical.Projected
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type*} [MeasurableSpace Z] {μ : Law} {B ξ a N : ℝ}
  (p : Projected Z μ B ξ a N)

def dampingCost (σ : ℝ) (x : Z × ℝ) : ℝ :=
  σ * (4 * Real.exp (2*ξ*N)) * p.model.trace x

theorem dampingCost_integrable (σ : ℝ) :
    Integrable (p.dampingCost σ) (normalProduct p.model.p : Measure (Z × ℝ)) :=
  (p.model.trace_integrable p.weight_measurable).const_mul _

theorem dampingCost_nonneg {σ : ℝ} (hs : 0 ≤ σ) (x : Z × ℝ) :
    0 ≤ p.dampingCost σ x := by
  have hn : 0 ≤ p.model.trace x := by simpa using p.model.finite_trace x ∅
  unfold dampingCost
  positivity

theorem dampingCost_integral {σ : ℝ} (hs : 0 ≤ σ) :
    (∫ x, p.dampingCost σ x ∂(normalProduct p.model.p : Measure (Z × ℝ))) ≤
      σ * (4 * Real.exp (2*ξ*N)) * (p.C * Real.exp (4*p.β*N)) := by
  unfold dampingCost
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left p.interpolated.stages.bound (by positivity)

variable {x : Z × ℝ}

/-- The clipping exception plays no role in the diagonal inverse identities. -/
theorem real_inverse (hx : x ∉ p.interpolated.excluded) :
    ∃ A : UnitTorusOperator, IsDomainInverse (p.model.A x) A ∧ p.model.X x = kernel16 A := by
  obtain ⟨hc,hg⟩ := p.interpolated.good_spectrum hx
  exact p.model.inverse x hc (fun i => abs_pos.mp ((Real.exp_pos _).trans_le (hg i)))

/-- Finiteness follows from counting finite subsets. This does not impose
any order on the eigenvalues as the sample varies. -/
theorem finite_low (hx : x ∉ p.interpolated.excluded) :
    {i : ℕ | |p.model.eigen x i| ≤ Real.exp (6*N)}.Finite := by
  have hc := (p.interpolated.good_spectrum hx).1
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (p.C * Real.exp (6*N)^2)
  obtain ⟨J,hJ,hcard⟩ := Set.Infinite.exists_subset_card_eq h n
  have hh : (J.card:ℝ) ≤ p.C * Real.exp (6*N)^2 :=
    p.interpolated.count x hc _ le_rfl J fun _ hi => hJ hi
  rw [hcard] at hh
  exact (not_le_of_gt hn) hh

private theorem inv_square {t e : ℝ} (ht : 0 ≤ t) (he : Real.exp (-t) ≤ |e|) :
    (e^2)⁻¹ ≤ 2 * Real.exp (2*t) * (1+e^2)⁻¹ := by
  have hp := sq_pos_of_ne_zero (abs_pos.mp ((Real.exp_pos _).trans_le he))
  have h₁ : 1 ≤ Real.exp (2*t) * e^2 := by
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 2
    rw [sq_abs] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
    push_cast
    linarith
  have h₂ : 1 ≤ Real.exp (2*t) := Real.one_le_exp (by positivity)
  rw [← div_eq_mul_inv,← one_div (e^2), div_le_div_iff₀ hp (by positivity)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hp.le]

theorem low_inverse_squares (hx : x ∉ p.interpolated.excluded) (J : Finset ℕ)
    (hj : ∀ i ∈ J, |p.model.eigen x i| ≤ Real.exp (6*N)) :
    ∑ i ∈ J, (p.model.eigen x i ^ 2)⁻¹ ≤
      4 * Real.exp (2*ξ*N) * p.model.trace x := by
  obtain ⟨hc,hg⟩ := p.interpolated.good_spectrum hx
  obtain ⟨hb,_,_,hN,ha⟩ := p.pos
  have ht : 0 ≤ ξ*N := mul_nonneg (by linarith only [p.small,hb,ha]) (zero_le_one.trans hN)
  have hlo : ∑ i ∈ J, (1+p.model.eigen x i ^ 2)⁻¹ ≤ 2 * p.model.trace x :=
    p.interpolated.low x hc J hj
  refine (Finset.sum_le_sum (s := J) (fun i _ =>
    inv_square (e := p.model.eigen x i) ht (hg i))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.exp (2*(ξ*N)))).trans_eq ?_
  rw [← mul_assoc (2:ℝ) ξ]
  ring

/-- Only low eigenvalues enter the nuclear cost. All higher frequencies
together cost at most σ exp(−12N) in operator norm. -/
theorem damping (hx : x ∉ p.interpolated.excluded)
    {σ : ℝ} (hs : 0 ≤ σ) {A R : UnitTorusOperator}
    (hA : IsDomainInverse (p.model.A x) A)
    (hR : IsDomainInverse (RealAxis.damp (p.model.A x) (Complex.I * (σ : ℂ))) R) :
    Nonempty (ShortTest.Damping A R (p.dampingCost σ x) (σ / Real.exp (6*N)^2)) := by
  have hfin := p.finite_low hx
  have hg (i : ℕ) : p.model.eigen x i ≠ 0 :=
    abs_pos.mp ((Real.exp_pos _).trans_le ((p.interpolated.good_spectrum hx).2 i))
  refine ⟨⟨p.model.v x.1,p.model.eigen x,hfin.toFinset,σ,Real.exp (6*N),hs,hg,
    ?_,?_,Real.exp_pos _,?_,le_rfl,?_⟩⟩
  · intro i
    have hh := hA.inverse_apply ⟨p.model.v x.1 i,p.model.mem x.1 i⟩
    rw [p.model.eig,map_smul] at hh
    exact (eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr (hg i))).mpr hh
  · intro i
    let z := (p.model.eigen x i : ℂ) - Complex.I * (σ : ℂ)
    have hz : |p.model.eigen x i| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
    have hn : z ≠ 0 := norm_pos_iff.mp ((abs_pos.mpr (hg i)).trans_le hz)
    have hh := hR.inverse_apply ⟨p.model.v x.1 i,p.model.mem x.1 i⟩
    change R (p.model.A x ⟨p.model.v x.1 i,p.model.mem x.1 i⟩ -
      (Complex.I * (σ : ℂ)) • p.model.v x.1 i) = p.model.v x.1 i at hh
    rw [p.model.eig, ← sub_smul, map_smul] at hh
    exact (eq_inv_smul_iff₀ hn).mpr hh
  · intro i hi
    exact (lt_of_not_ge (fun h => hi (hfin.mem_toFinset.mpr h))).le
  · rw [dampingCost,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (p.low_inverse_squares hx _ (fun i hi => hfin.mem_toFinset.mp hi)) hs

end Critical.Projected
