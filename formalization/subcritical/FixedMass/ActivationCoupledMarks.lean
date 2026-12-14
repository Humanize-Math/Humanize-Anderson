import FixedMass.ActivationFreshMarks

/-! Conditional law of the two activation histories in v9, §10.3. -/

open scoped BigOperators

noncomputable section
namespace FixedMass.ActivationDecisionTree

/-- Two configurations may use a common mark only when their two
conditional probabilities agree. Elsewhere each decision consumes
its own fresh mark. -/
inductive Coupling (t : ℝ) :
    {n m : ℕ} → ActivationDecisionTree n → ActivationDecisionTree m → Type
  | empty : Coupling t .empty .empty
  | left {n m} {d : ActivationDecision} {next : Bool → ActivationDecisionTree n}
      {u : ActivationDecisionTree m} :
      (∀ b, Coupling t (next b) u) → Coupling t (.split d next) u
  | right {n m} {d : ActivationDecision} {next : Bool → ActivationDecisionTree m}
      {u : ActivationDecisionTree n} :
      (∀ b, Coupling t u (next b)) → Coupling t u (.split d next)
  | shared {n m} {d e : ActivationDecision} {next : Bool → ActivationDecisionTree n}
      {next' : Bool → ActivationDecisionTree m} :
      d.probability t = e.probability t →
      (∀ b, Coupling t (next b) (next' b)) → Coupling t (.split d next) (.split e next')

namespace Coupling

def weight {t : ℝ} : {n m : ℕ} → {u : ActivationDecisionTree n} →
    {v : ActivationDecisionTree m} → Coupling t u v → History n → History m → ℝ
  | _, _, _, _, .empty, _, _ => 1
  | _, _, .split d _, _, .left next, p, q =>
    d.factor t p.1 * (next p.1).weight p.2 q
  | _, _, _, .split d _, .right next, p, q =>
    d.factor t q.1 * (next q.1).weight p q.2
  | _, _, .split d _, .split _ _, .shared _ next, p, q =>
    if p.1 = q.1 then d.factor t p.1 * (next p.1).weight p.2 q.2 else 0

private theorem sum_history_succ {n : ℕ} (f : History (n + 1) → ℝ) :
    (∑ p : History (n + 1), f p) = ∑ b : Bool, ∑ q : History n, f (b, q) :=
  Fintype.sum_prod_type f

private theorem sum_factor (d : ActivationDecision) (t : ℝ) :
    (∑ b : Bool, d.factor t b) = 1 := by
  simp [Fintype.sum_bool, ActivationDecision.factor]

private theorem factor_congr {d e : ActivationDecision} {t : ℝ} (b : Bool)
    (h : d.probability t = e.probability t) : d.factor t b = e.factor t b := by
  cases b <;> simp [ActivationDecision.factor, h]

/-- Left marginal of the fresh-mark coupling. -/
theorem sum_weight_right {t : ℝ} {n m : ℕ} {u : ActivationDecisionTree n}
    {v : ActivationDecisionTree m} (c : Coupling t u v) (p : History n) :
    (∑ q : History m, c.weight p q) = u.weight t p := by
  induction c with
  | empty => simp [weight, ActivationDecisionTree.weight, historyFintype, History]
  | left _ ih =>
    simp only [weight, ← Finset.mul_sum, ih, ActivationDecisionTree.weight]
  | right next ih =>
    rw [sum_history_succ]
    simp only [weight, ← Finset.mul_sum, ih, ← Finset.sum_mul, sum_factor, one_mul]
  | shared _ next ih =>
    rw [sum_history_succ]
    rcases p with ⟨b, p⟩
    change (∑ e : Bool, ∑ q, (if b = e then _ else 0)) = _
    cases b <;> simp [Fintype.sum_bool, ← Finset.mul_sum, ih, ActivationDecisionTree.weight]

/-- Right marginal of the fresh-mark coupling. -/
theorem sum_weight_left {t : ℝ} {n m : ℕ} {u : ActivationDecisionTree n}
    {v : ActivationDecisionTree m} (c : Coupling t u v) (q : History m) :
    (∑ p : History n, c.weight p q) = v.weight t q := by
  induction c with
  | empty => simp [weight, ActivationDecisionTree.weight, historyFintype, History]
  | left next ih =>
    rw [sum_history_succ]
    simp only [weight, ← Finset.mul_sum, ih, ← Finset.sum_mul, sum_factor, one_mul]
  | right _ ih =>
    simp only [weight, ← Finset.mul_sum, ih, ActivationDecisionTree.weight]
  | shared h next ih =>
    rw [sum_history_succ]
    rcases q with ⟨b, q⟩
    cases b <;> simp [weight, Fintype.sum_bool, ← Finset.mul_sum, ih,
      ActivationDecisionTree.weight, factor_congr _ h]

end Coupling
end FixedMass.ActivationDecisionTree
