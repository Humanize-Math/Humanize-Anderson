import FixedMass.ActivationUniformCoupling
import FixedMass.ActivationRayleighScore
import FixedMass.BernoulliDerivativeCost

/-! A stage has a batch of decisions whose probabilities all use the
same pre-stage state. A later stage can depend on the entire batch. -/

open Function MeasureTheory
open scoped BigOperators

noncomputable section
namespace FixedMass.ActivationDecisionTree

def prependBatch {m : ℕ} : (n : ℕ) → (Fin n → ActivationDecision) →
    ((Fin n → Bool) → ActivationDecisionTree m) → ActivationDecisionTree (m+n)
  | 0,_,F => F Fin.elim0
  | n+1,d,F => .split (d 0) fun b ↦ prependBatch n (d ∘ Fin.succ) (fun w ↦ F (Fin.cons b w))

def splitBatchHistory {m : ℕ} : (n : ℕ) → History (m+n) → (Fin n → Bool) × History m
  | 0,h => (Fin.elim0,h)
  | n+1,h =>
      let u := splitBatchHistory n h.2
      (Fin.cons h.1 u.1,u.2)

def joinBatchHistory {m : ℕ} : (n : ℕ) → (Fin n → Bool) × History m → History (m+n)
  | 0,w => w.2
  | n+1,w => (w.1 0,joinBatchHistory n (w.1 ∘ Fin.succ,w.2))

def batchHistoryEquiv (m n : ℕ) : History (m+n) ≃ (Fin n → Bool) × History m where
  toFun := splitBatchHistory n
  invFun := joinBatchHistory n
  left_inv := by
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      change (h.1,joinBatchHistory n (splitBatchHistory n h.2)) = h
      rw [ih]
      exact Prod.eta _
  right_inv := by
    induction n with
    | zero =>
      intro w
      exact Prod.ext (funext fun i ↦ i.elim0) rfl
    | succ n ih =>
      intro w
      change (Fin.cons (w.1 0) (splitBatchHistory n (joinBatchHistory n (w.1 ∘ Fin.succ,w.2))).1,
        (splitBatchHistory n (joinBatchHistory n (w.1 ∘ Fin.succ,w.2))).2) = w
      rw [ih]
      apply Prod.ext
      · funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
      · rfl

theorem weight_prependBatch {m : ℕ} (n : ℕ) (d : Fin n → ActivationDecision)
    (F : (Fin n → Bool) → ActivationDecisionTree m) (t : ℝ) (h : History (m+n)) :
    let b := splitBatchHistory n h
    (prependBatch n d F).weight t h =
      (∏ i : Fin n, (d i).factor t (b.1 i))*(F b.1).weight t b.2 := by
  intro b
  induction n with
  | zero => simp [prependBatch,splitBatchHistory,b]
  | succ n ih =>
      let w := splitBatchHistory n h.2
      change (d 0).factor t h.1 *
        (prependBatch n (d ∘ Fin.succ) (fun u ↦ F (Fin.cons h.1 u))).weight t h.2 =
        (∏ i : Fin (n+1), (d i).factor t (Fin.cons (α := fun _ ↦ Bool) h.1 w.1 i))*
          (F (Fin.cons h.1 w.1)).weight t w.2
      rw [ih (d ∘ Fin.succ) (fun u ↦ F (Fin.cons h.1 u)) h.2,Fin.prod_univ_succ]
      simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ,mul_assoc]
      rfl

theorem score_prependBatch {m : ℕ} (n : ℕ) (d : Fin n → ActivationDecision)
    (F : (Fin n → Bool) → ActivationDecisionTree m) (t : ℝ) (h : History (m+n)) :
    let b := splitBatchHistory n h
    (prependBatch n d F).score t h =
      (∑ i : Fin n, (d i).relativeScore t)+(F b.1).score t b.2 := by
  intro b
  induction n with
  | zero => simp [prependBatch,splitBatchHistory,b]
  | succ n ih =>
      let w := splitBatchHistory n h.2
      change (d 0).relativeScore t +
        (prependBatch n (d ∘ Fin.succ) (fun u ↦ F (Fin.cons h.1 u))).score t h.2 =
        (∑ i : Fin (n+1), (d i).relativeScore t)+(F (Fin.cons h.1 w.1)).score t w.2
      rw [ih (d ∘ Fin.succ) (fun u ↦ F (Fin.cons h.1 u)) h.2,Fin.sum_univ_succ]
      simp only [Function.comp_apply,add_assoc]
      rfl

theorem hasDerivs_prependBatch {m : ℕ} (n : ℕ) (d : Fin n → ActivationDecision)
    (F : (Fin n → Bool) → ActivationDecisionTree m) (t : ℝ)
    (hd : ∀ i, HasDerivAt (d i).probability ((d i).probabilityDeriv t) t)
    (hF : ∀ b, (F b).HasDerivs t) :
    (prependBatch n d F).HasDerivs t := by
  induction n with
  | zero => exact hF Fin.elim0
  | succ n ih =>
      exact ⟨hd 0,fun b ↦ ih (d ∘ Fin.succ) (fun u ↦ F (Fin.cons b u))
        (fun i ↦ hd i.succ) (fun u ↦ hF (Fin.cons b u))⟩

theorem scoreBound_prependBatch {m : ℕ} (n : ℕ) (d : Fin n → ActivationDecision)
    (F : (Fin n → Bool) → ActivationDecisionTree m) (t E : ℝ)
    (hd : ∀ i, 0 ≤ (d i).probability t ∧ (d i).probability t ≤ 1 ∧ 0 ≤ (d i).relativeScore t ∧
      |(d i).probabilityDeriv t| ≤ (d i).relativeScore t*((d i).probability t*(1-(d i).probability t))+E)
    (hF : ∀ b, (F b).ScoreBound (fun _ ↦ E) t) :
    (prependBatch n d F).ScoreBound (fun _ ↦ E) t := by
  induction n with
  | zero => exact hF Fin.elim0
  | succ n ih =>
      exact ⟨(hd 0).1,(hd 0).2.1,(hd 0).2.2.1,(hd 0).2.2.2,
        fun b ↦ ih (d ∘ Fin.succ) (fun u ↦ F (Fin.cons b u))
          (fun i ↦ hd i.succ) (fun u ↦ hF (Fin.cons b u))⟩

end FixedMass.ActivationDecisionTree
