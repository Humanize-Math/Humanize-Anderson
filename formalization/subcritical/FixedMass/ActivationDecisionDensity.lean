import FixedMass.ActivationScore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-! Conditional Bernoulli products for the real-axis score in v9, §10.3. -/

open Function
open scoped BigOperators

noncomputable section
namespace FixedMass

/-- At each candidate the probability and its derivative can depend on the
decisions already made. A node records one fresh Bernoulli decision. -/
structure ActivationDecision where
  probability : ℝ → ℝ
  probabilityDeriv : ℝ → ℝ
  relativeScore : ℝ → ℝ

def ActivationDecision.factor (d : ActivationDecision) (t : ℝ) : Bool → ℝ
  | true => d.probability t
  | false => 1 - d.probability t

def ActivationDecision.factorDeriv (d : ActivationDecision) (t : ℝ) : Bool → ℝ
  | true => d.probabilityDeriv t
  | false => -d.probabilityDeriv t

private theorem ActivationDecision.factor_nonneg (d : ActivationDecision) (t : ℝ)
    (h₀ : 0 ≤ d.probability t) (h₁ : d.probability t ≤ 1) (b : Bool) :
    0 ≤ d.factor t b := by
  cases b <;> simp [factor, h₀, sub_nonneg.mpr h₁]

private theorem ActivationDecision.prod_le_factor (d : ActivationDecision) (t : ℝ)
    (h₀ : 0 ≤ d.probability t) (h₁ : d.probability t ≤ 1) (b : Bool) :
    d.probability t * (1 - d.probability t) ≤ d.factor t b := by
  cases b with
  | false =>
    simpa [factor] using mul_le_of_le_one_left (sub_nonneg.mpr h₁) h₁
  | true =>
    simpa [factor] using mul_le_of_le_one_right h₀ (by linarith : 1 - d.probability t ≤ 1)

private theorem ActivationDecision.abs_factorDeriv (d : ActivationDecision) (t : ℝ)
    (b : Bool) : |d.factorDeriv t b| = |d.probabilityDeriv t| := by
  cases b <;> simp [factorDeriv]

private theorem ActivationDecision.hasDerivAt_factor (d : ActivationDecision) (t : ℝ)
    (h : HasDerivAt d.probability (d.probabilityDeriv t) t) (b : Bool) :
    HasDerivAt (fun x ↦ d.factor x b) (d.factorDeriv t b) t := by
  cases b with
  | false => simpa [factor, factorDeriv] using (hasDerivAt_const t (1 : ℝ)).sub h
  | true => exact h

/-- The branches enumerate full histories in the order of the candidates. -/
inductive ActivationDecisionTree : ℕ → Type
  | empty : ActivationDecisionTree 0
  | split {n : ℕ} (decision : ActivationDecision) (next : Bool → ActivationDecisionTree n) :
      ActivationDecisionTree (n + 1)

namespace ActivationDecisionTree

def History : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × History n

instance historyFintype : (n : ℕ) → Fintype (History n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := historyFintype n
    inferInstanceAs (Fintype (Bool × History n))

def weight : {n : ℕ} → ActivationDecisionTree n → ℝ → History n → ℝ
  | _, .empty, _, _ => 1
  | _, .split d next, t, p =>
      d.factor t p.1 * (next p.1).weight t p.2

def weightDeriv : {n : ℕ} → ActivationDecisionTree n → ℝ → History n → ℝ
  | _, .empty, _, _ => 0
  | _, .split d next, t, p =>
      d.factorDeriv t p.1 * (next p.1).weight t p.2 +
        d.factor t p.1 * (next p.1).weightDeriv t p.2

def score : {n : ℕ} → ActivationDecisionTree n → ℝ → History n → ℝ
  | _, .empty, _, _ => 0
  | _, .split d next, t, p => d.relativeScore t + (next p.1).score t p.2

/-- The additive score terms carry the product of every decision other
than the one differentiated. The error at the root of `split` is
indexed by the number of remaining decisions. -/
def droppedWeight (err : ℕ → ℝ) :
    {n : ℕ} → ActivationDecisionTree n → ℝ → History n → ℝ
  | _, .empty, _, _ => 0
  | _ + 1, .split (n := n) d next, t, p =>
      err n * (next p.1).weight t p.2 +
        d.factor t p.1 * (next p.1).droppedWeight err t p.2

/-- The score condition uses the same additive bound at a given
candidate over all preceding histories. -/
def ScoreBound (err : ℕ → ℝ) (t : ℝ) : {n : ℕ} → ActivationDecisionTree n → Prop
  | _, .empty => True
  | _ + 1, .split (n := n) d next =>
      0 ≤ d.probability t ∧ d.probability t ≤ 1 ∧ 0 ≤ d.relativeScore t ∧
      |d.probabilityDeriv t| ≤
        d.relativeScore t * (d.probability t * (1 - d.probability t)) + err n ∧
      ∀ b, (next b).ScoreBound err t

def HasDerivs (t : ℝ) : {n : ℕ} → ActivationDecisionTree n → Prop
  | _, .empty => True
  | _, .split d next =>
      HasDerivAt d.probability (d.probabilityDeriv t) t ∧ ∀ b, (next b).HasDerivs t

theorem hasDerivAt_weight {n : ℕ} (tree : ActivationDecisionTree n) (t : ℝ)
    (h : tree.HasDerivs t) (p : History n) :
    HasDerivAt (fun x ↦ tree.weight x p) (tree.weightDeriv t p) t := by
  induction tree with
  | empty => exact hasDerivAt_const t 1
  | split d next ih =>
    exact (d.hasDerivAt_factor t h.1 p.1).mul (ih p.1 (h.2 p.1) p.2)

theorem weight_nonneg {n : ℕ} (tree : ActivationDecisionTree n)
    (err : ℕ → ℝ) (t : ℝ) (h : tree.ScoreBound err t) (p : History n) :
    0 ≤ tree.weight t p := by
  induction tree with
  | empty => exact zero_le_one
  | split d next ih =>
    exact mul_nonneg (d.factor_nonneg t h.1 h.2.1 p.1) (ih p.1 (h.2.2.2.2 p.1) p.2)

theorem score_nonneg {n : ℕ} (tree : ActivationDecisionTree n)
    (err : ℕ → ℝ) (t : ℝ) (h : tree.ScoreBound err t) (p : History n) :
    0 ≤ tree.score t p := by
  induction tree with
  | empty => exact le_rfl
  | split d next ih => exact add_nonneg h.2.2.1 (ih p.1 (h.2.2.2.2 p.1) p.2)

private theorem sum_history_succ {n : ℕ} (f : History (n + 1) → ℝ) :
    (∑ p : History (n + 1), f p) = ∑ b : Bool, ∑ q : History n, f (b, q) :=
  Fintype.sum_prod_type f

/-- Fresh conditional decisions normalize even when each decision uses
the results of every preceding one. -/
theorem sum_weight {n : ℕ} (tree : ActivationDecisionTree n) (t : ℝ) :
    (∑ p : History n, tree.weight t p) = 1 := by
  induction tree with
  | empty => simp [weight, historyFintype, History]
  | split d next ih =>
    rw [sum_history_succ]
    simp only [weight, ← Finset.mul_sum, ih, mul_one]
    simp [Fintype.sum_bool, ActivationDecision.factor]

theorem droppedWeight_nonneg {n : ℕ} (tree : ActivationDecisionTree n)
    (err : ℕ → ℝ) (t : ℝ) (h : tree.ScoreBound err t)
    (hErr : ∀ i, 0 ≤ err i) (p : History n) :
    0 ≤ tree.droppedWeight err t p := by
  induction tree with
  | empty => exact le_rfl
  | split d next ih =>
    exact add_nonneg
      (mul_nonneg (hErr _) ((next p.1).weight_nonneg err t (h.2.2.2.2 p.1) p.2))
      (mul_nonneg (d.factor_nonneg t h.1 h.2.1 p.1) (ih p.1 (h.2.2.2.2 p.1) p.2))

/-- Both outcomes of the removed decision are included, even when
one has probability zero. The continuation probabilities sum to one
for either outcome. -/
theorem sum_droppedWeight {n : ℕ} (tree : ActivationDecisionTree n)
    (err : ℕ → ℝ) (t : ℝ) :
    (∑ p : History n, tree.droppedWeight err t p) = 2 * ∑ i ∈ Finset.range n, err i := by
  induction tree with
  | empty => simp [droppedWeight, historyFintype, History]
  | @split n d next ih =>
    rw [sum_history_succ, Finset.sum_range_succ]
    simp only [droppedWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_weight, ih, mul_one]
    simp only [Fintype.sum_bool, ActivationDecision.factor]
    ring

theorem abs_weightDeriv_le {n : ℕ} (tree : ActivationDecisionTree n)
    (err : ℕ → ℝ) (t : ℝ) (h : tree.ScoreBound err t) (p : History n) :
    |tree.weightDeriv t p| ≤
      tree.weight t p * tree.score t p + tree.droppedWeight err t p := by
  induction tree with
  | empty => simp [weight, weightDeriv, score, droppedWeight]
  | split d next ih =>
    have hnext := h.2.2.2.2 p.1
    have htail := (next p.1).weight_nonneg err t hnext p.2
    have hfactor := d.factor_nonneg t h.1 h.2.1 p.1
    have hhead := h.2.2.2.1.trans
      (add_le_add_right
        (mul_le_mul_of_nonneg_left (d.prod_le_factor t h.1 h.2.1 p.1) h.2.2.1) _)
    simp only [weightDeriv, weight, score, droppedWeight]
    calc
      _ ≤ |d.factorDeriv t p.1 * (next p.1).weight t p.2| +
          |d.factor t p.1 * (next p.1).weightDeriv t p.2| := abs_add_le _ _
      _ ≤ (d.relativeScore t * d.factor t p.1 + err _) * (next p.1).weight t p.2 +
          d.factor t p.1 * ((next p.1).weight t p.2 * (next p.1).score t p.2 +
            (next p.1).droppedWeight err t p.2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg htail, abs_of_nonneg hfactor,
          d.abs_factorDeriv]
        exact add_le_add (mul_le_mul_of_nonneg_right hhead htail)
          (mul_le_mul_of_nonneg_left (ih p.1 hnext p.2) hfactor)
      _ = _ := by ring

/-- The differentiated branch weights contribute a density relative
to the original law and a uniform additive term. -/
theorem sum_abs_weightDeriv_mul_le {n : ℕ} (tree : ActivationDecisionTree n)
    (err : ℕ → ℝ) (t M : ℝ) (h : tree.ScoreBound err t) (hErr : ∀ i, 0 ≤ err i)
    (F : History n → ℝ) (hF₀ : ∀ p, 0 ≤ F p) (hF : ∀ p, F p ≤ M) :
    (∑ p : History n, |tree.weightDeriv t p| * F p) ≤
      (∑ p : History n, tree.weight t p * tree.score t p * F p) +
        2 * (∑ i ∈ Finset.range n, err i) * M := by
  calc
    _ ≤ ∑ p : History n,
        (tree.weight t p * tree.score t p + tree.droppedWeight err t p) * F p :=
      Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
        (tree.abs_weightDeriv_le err t h p) (hF₀ p)
    _ = (∑ p : History n, tree.weight t p * tree.score t p * F p) +
        ∑ p : History n, tree.droppedWeight err t p * F p := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ (∑ p : History n, tree.weight t p * tree.score t p * F p) +
        ∑ p : History n, tree.droppedWeight err t p * M :=
      add_le_add_left (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hF p)
        (tree.droppedWeight_nonneg err t h hErr p)) _
    _ = _ := by rw [← Finset.sum_mul, sum_droppedWeight]

section Inserted

variable {n : ℕ} (tree : ActivationDecisionTree n)

/-- Real-axis weight for one history with an inserted candidate.
Its activation is averaged separately, without changing this history. -/
def insertedWeight (ρ : ℝ → ℝ) (q : History n → ℝ → ℝ) (t : ℝ) (p : History n) : ℝ :=
  ρ t * tree.weight t p * q p t

def insertedWeightDeriv (ρ ρ' : ℝ → ℝ) (q q' : History n → ℝ → ℝ)
    (t : ℝ) (p : History n) : ℝ :=
  ρ' t * tree.weight t p * q p t + ρ t * tree.weightDeriv t p * q p t +
    ρ t * tree.weight t p * q' p t

theorem hasDerivAt_insertedWeight (ρ ρ' : ℝ → ℝ) (q q' : History n → ℝ → ℝ)
    (t : ℝ) (p : History n) (h : tree.HasDerivs t) (hρ' : HasDerivAt ρ (ρ' t) t)
    (hq' : HasDerivAt (q p) (q' p t) t) :
    HasDerivAt (fun x ↦ tree.insertedWeight ρ q x p)
      (tree.insertedWeightDeriv ρ ρ' q q' t p) t := by
  convert (hρ'.mul (tree.hasDerivAt_weight t h p)).mul hq' using 1
  simp only [insertedWeightDeriv]
  ring

private theorem abs_insertedWeightDeriv_le (ρ ρ' : ℝ → ℝ)
    (q q' : History n → ℝ → ℝ) (err : ℕ → ℝ) (t B Q : ℝ)
    (h : tree.ScoreBound err t) (hErr : ∀ i, 0 ≤ err i)
    (hρ : 0 ≤ ρ t) (hρ' : |ρ' t| ≤ ρ t * B)
    (hB : 0 ≤ B) (p : History n) (I : ℝ)
    (hq₀ : 0 ≤ q p t) (hq₁ : q p t ≤ 1) (hqI : q p t ≤ I)
    (hq' : |q' p t| ≤ Q * I) :
    |tree.insertedWeightDeriv ρ ρ' q q' t p| ≤
      ρ t * tree.weight t p * (I * (B + Q + tree.score t p)) +
        ρ t * tree.droppedWeight err t p := by
  have hw := tree.weight_nonneg err t h p
  have hs := tree.score_nonneg err t h p
  have he := tree.droppedWeight_nonneg err t h hErr p
  have hFirst : |ρ' t| * tree.weight t p * q p t ≤
      ρ t * B * tree.weight t p * I :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ' hw) hq₀).trans
      (mul_le_mul_of_nonneg_left hqI (by positivity))
  have hSecond : ρ t * |tree.weightDeriv t p| * q p t ≤
      ρ t * (tree.weight t p * tree.score t p * I + tree.droppedWeight err t p) := by
    calc
      _ ≤ ρ t * (tree.weight t p * tree.score t p + tree.droppedWeight err t p) * q p t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (tree.abs_weightDeriv_le err t h p) hρ) hq₀
      _ = ρ t * (tree.weight t p * tree.score t p * q p t +
            tree.droppedWeight err t p * q p t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hqI (mul_nonneg hw hs))
          (mul_le_of_le_one_right he hq₁)) hρ
  have hThird : ρ t * tree.weight t p * |q' p t| ≤
      ρ t * tree.weight t p * (Q * I) :=
    mul_le_mul_of_nonneg_left hq' (mul_nonneg hρ hw)
  unfold insertedWeightDeriv
  have habs₁ : |ρ' t * tree.weight t p * q p t| =
      |ρ' t| * tree.weight t p * q p t := by
    rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hq₀]
  have habs₂ : |ρ t * tree.weightDeriv t p * q p t| =
      ρ t * |tree.weightDeriv t p| * q p t := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg hq₀]
  have habs₃ : |ρ t * tree.weight t p * q' p t| =
      ρ t * tree.weight t p * |q' p t| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg hw]
  calc
    |ρ' t * tree.weight t p * q p t + ρ t * tree.weightDeriv t p * q p t +
          ρ t * tree.weight t p * q' p t| ≤
        (|ρ' t| * tree.weight t p * q p t + ρ t * |tree.weightDeriv t p| * q p t) +
          ρ t * tree.weight t p * |q' p t| := by
      rw [← habs₁, ← habs₂, ← habs₃]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ (ρ t * B * tree.weight t p * I +
        ρ t * (tree.weight t p * tree.score t p * I + tree.droppedWeight err t p)) +
        ρ t * tree.weight t p * (Q * I) := add_le_add (add_le_add hFirst hSecond) hThird
    _ = _ := by ring

/-- The real conditional Gaussian/Bernoulli score at a fixed coordinate.
Taking `I` to be the indicator of the inserted point's spectral
event keeps that indicator in each relative term. -/
theorem sum_abs_insertedWeightDeriv_mul_le (ρ ρ' : ℝ → ℝ)
    (q q' : History n → ℝ → ℝ) (err : ℕ → ℝ) (t B Q M : ℝ)
    (h : tree.ScoreBound err t) (hErr : ∀ i, 0 ≤ err i)
    (hρ : 0 ≤ ρ t) (hρ' : |ρ' t| ≤ ρ t * B) (hB : 0 ≤ B)
    (I F : History n → ℝ) (hF₀ : ∀ p, 0 ≤ F p) (hF : ∀ p, F p ≤ M)
    (hq₀ : ∀ p, 0 ≤ q p t) (hq₁ : ∀ p, q p t ≤ 1)
    (hqI : ∀ p, q p t ≤ I p) (hq' : ∀ p, |q' p t| ≤ Q * I p) :
    (∑ p : History n, |tree.insertedWeightDeriv ρ ρ' q q' t p| * F p) ≤
      (∑ p : History n, ρ t * tree.weight t p * (I p * (B + Q + tree.score t p)) * F p) +
        ρ t * (2 * ∑ i ∈ Finset.range n, err i) * M := by
  calc
    _ ≤ ∑ p : History n, (ρ t * tree.weight t p *
        (I p * (B + Q + tree.score t p)) + ρ t * tree.droppedWeight err t p) * F p :=
      Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
        (tree.abs_insertedWeightDeriv_le ρ ρ' q q' err t B Q h hErr hρ hρ' hB p (I p)
          (hq₀ p) (hq₁ p) (hqI p) (hq' p)) (hF₀ p)
    _ ≤ (∑ p : History n, ρ t * tree.weight t p * (I p * (B + Q + tree.score t p)) * F p) +
        ∑ p : History n, ρ t * tree.droppedWeight err t p * M := by
      simp only [add_mul, Finset.sum_add_distrib]
      apply add_le_add_left
      exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hF p)
        (mul_nonneg hρ (tree.droppedWeight_nonneg err t h hErr p))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, sum_droppedWeight]

end Inserted
end ActivationDecisionTree
end FixedMass
