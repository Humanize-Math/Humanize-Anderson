import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-! Differentiate finitely many independent Bernoulli factors without
paying for the number of possible activation histories. -/

open Filter Function
open scoped BigOperators

namespace FixedMass
noncomputable section

def bernoulliFactor (p : ℝ → ℝ) (b : Bool) (t : ℝ) : ℝ := if b then p t else 1 - p t

def independentBernoulliWeight {n : ℕ} (p : Fin n → ℝ → ℝ) (b : Fin n → Bool) (t : ℝ) : ℝ :=
  ∏ i : Fin n, bernoulliFactor (p i) (b i) t

theorem bernoulliFactor_nonneg {p : ℝ → ℝ} (t : ℝ) (h : 0 ≤ p t ∧ p t ≤ 1) (b : Bool) :
    0 ≤ bernoulliFactor p b t := by
  cases b
  · exact sub_nonneg.mpr h.2
  · exact h.1

theorem independentBernoulliWeight_nonneg {n : ℕ} (p : Fin n → ℝ → ℝ) (b : Fin n → Bool) (t : ℝ)
    (h : ∀ i, 0 ≤ p i t ∧ p i t ≤ 1) : 0 ≤ independentBernoulliWeight p b t :=
  Finset.prod_nonneg fun i _ ↦ bernoulliFactor_nonneg t (h i) (b i)

theorem sum_independentBernoulliWeight {n : ℕ} (p : Fin n → ℝ → ℝ) (t : ℝ) :
    (∑ b : Fin n → Bool, independentBernoulliWeight p b t) = 1 := by
  unfold independentBernoulliWeight
  calc
    _ = ∏ i : Fin n, ∑ b : Bool, bernoulliFactor (p i) b t :=
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ bernoulliFactor (p i) b t)).symm
    _ = _ := by simp [Fintype.sum_bool, bernoulliFactor]

private def boolConsEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun b := (b 0, fun i ↦ b i.succ)
  left_inv := fun _ ↦ rfl
  right_inv := by
    intro b
    funext i
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl

private theorem hasDerivAt_bernoulliFactor {p : ℝ → ℝ} {t : ℝ} (hb : DifferentiableAt ℝ p t) (b : Bool) :
    HasDerivAt (bernoulliFactor p b) (if b then deriv p t else -(deriv p t)) t := by
  cases b
  · simpa only [bernoulliFactor, Bool.false_eq_true, if_false, zero_sub] using
      HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) hb.hasDerivAt
  · exact hb.hasDerivAt

theorem differentiableAt_independentBernoulliWeight {n : ℕ} (p : Fin n → ℝ → ℝ) (b : Fin n → Bool)
    (t : ℝ) (hP : ∀ i, DifferentiableAt ℝ (p i) t) :
    DifferentiableAt ℝ (independentBernoulliWeight p b) t := by
  classical
  exact (HasDerivAt.finset_prod (u := Finset.univ)
    (fun i _ ↦ hasDerivAt_bernoulliFactor (hP i) (b i))).differentiableAt

/-- Later decisions normalize, leaving a factor of two for the two
outcomes at the differentiated Bernoulli decision. -/
theorem sum_abs_deriv_independentBernoulliWeight_le {n : ℕ} (p : Fin n → ℝ → ℝ) (t : ℝ)
    (hP : ∀ i, DifferentiableAt ℝ (p i) t) (hI : ∀ i, 0 ≤ p i t ∧ p i t ≤ 1) :
    (∑ b : Fin n → Bool, |deriv (independentBernoulliWeight p b) t|) ≤ 2 * ∑ i, |deriv (p i) t| := by
  classical
  induction n with
  | zero =>
    have hD (b : Fin 0 → Bool) : deriv (independentBernoulliWeight p b) t = 0 := by
      change deriv (fun s ↦ ∏ i : Fin 0, bernoulliFactor (p i) (b i) s) t = 0
      simp
    simp [hD]
  | succ n ih =>
    let q (j : Fin n) := p j.succ
    have hQ (j : Fin n) : DifferentiableAt ℝ (q j) t := hP j.succ
    have hQI (j : Fin n) : 0 ≤ q j t ∧ q j t ≤ 1 := hI j.succ
    have hW (b : Bool) (a : Fin n → Bool) : independentBernoulliWeight p (Fin.cons b a) =
        fun s ↦ bernoulliFactor (p 0) b s * independentBernoulliWeight q a s := by
      funext s
      rw [independentBernoulliWeight, Fin.prod_univ_succ]
      rfl
    have hBound (b : Bool) (a : Fin n → Bool) : |deriv (independentBernoulliWeight p (Fin.cons b a)) t| ≤
        |deriv (p 0) t| * independentBernoulliWeight q a t +
          bernoulliFactor (p 0) b t * |deriv (independentBernoulliWeight q a) t| := by
      rw [hW, ((hasDerivAt_bernoulliFactor (hP 0) b).mul
        (differentiableAt_independentBernoulliWeight q a t hQ).hasDerivAt).deriv]
      have hN := independentBernoulliWeight_nonneg q a t hQI
      have hB := bernoulliFactor_nonneg t (hI 0) b
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg hN]
        cases b <;> simp)
    calc
      _ = ∑ b : Bool, ∑ a : Fin n → Bool, |deriv (independentBernoulliWeight p (Fin.cons b a)) t| := by
        rw [← (boolConsEquiv n).sum_comp (fun b ↦ |deriv (independentBernoulliWeight p b) t|),
          Fintype.sum_prod_type]
        rfl
      _ ≤ ∑ b : Bool, (|deriv (p 0) t| +
          bernoulliFactor (p 0) b t * (2 * ∑ j : Fin n, |deriv (q j) t|)) := by
        refine Finset.sum_le_sum fun b _ ↦ (Finset.sum_le_sum fun a _ ↦ hBound b a).trans ?_
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_independentBernoulliWeight, mul_one]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (ih q hQ hQI)
          (bernoulliFactor_nonneg t (hI 0) b)) _
      _ = _ := by
        rw [Fin.sum_univ_succ, Fintype.sum_bool]
        simp only [q, bernoulliFactor, Bool.false_eq_true, if_false, if_true]
        ring

end
end FixedMass
