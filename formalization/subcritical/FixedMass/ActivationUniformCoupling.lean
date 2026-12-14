import FixedMass.ActivationCoupledMarks

/-! A shared decision with equal probability on the full real Gaussian
line has a single Bernoulli score in the coupled history. -/

open Filter Function MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass.ActivationDecisionTree

inductive UniformCoupling : {n m : ℕ} → ActivationDecisionTree n → ActivationDecisionTree m → Type
  | empty : UniformCoupling .empty .empty
  | left {n m} {d : ActivationDecision} {next : Bool → ActivationDecisionTree n}
      {u : ActivationDecisionTree m} :
      (∀ b, UniformCoupling (next b) u) → UniformCoupling (.split d next) u
  | right {n m} {d : ActivationDecision} {next : Bool → ActivationDecisionTree m}
      {u : ActivationDecisionTree n} :
      (∀ b, UniformCoupling u (next b)) → UniformCoupling u (.split d next)
  | shared {n m} {d e : ActivationDecision} {next : Bool → ActivationDecisionTree n}
      {next' : Bool → ActivationDecisionTree m} :
      d.probability = e.probability →
      (∀ b, UniformCoupling (next b) (next' b)) → UniformCoupling (.split d next) (.split e next')

namespace UniformCoupling

def atCoordinate (t : ℝ) : {n m : ℕ} → {u : ActivationDecisionTree n} → {v : ActivationDecisionTree m} →
    UniformCoupling u v → Coupling t u v
  | _,_,_,_,.empty => .empty
  | _,_,_,_,.left k => .left fun b ↦ (k b).atCoordinate t
  | _,_,_,_,.right k => .right fun b ↦ (k b).atCoordinate t
  | _,_,_,_,.shared h k => .shared (congrFun h t) fun b ↦ (k b).atCoordinate t

def weight {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t : ℝ) (p : History n) (q : History m) : ℝ :=
  (c.atCoordinate t).weight p q

theorem sum_weight_right {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t : ℝ) (p : History n) :
    (∑ q : History m, c.weight t p q) = u.weight t p :=
  (c.atCoordinate t).sum_weight_right p

theorem sum_weight_left {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t : ℝ) (q : History m) :
    (∑ p : History n, c.weight t p q) = v.weight t q :=
  (c.atCoordinate t).sum_weight_left q

def weightDeriv (t : ℝ) : {n m : ℕ} → {u : ActivationDecisionTree n} → {v : ActivationDecisionTree m} →
    UniformCoupling u v → History n → History m → ℝ
  | _,_,_,_,.empty,_,_ => 0
  | _,_,.split d _,_,.left k,p,q =>
      d.factorDeriv t p.1*(k p.1).weight t p.2 q + d.factor t p.1*(k p.1).weightDeriv t p.2 q
  | _,_,_,.split d _,.right k,p,q =>
      d.factorDeriv t q.1*(k q.1).weight t p q.2 + d.factor t q.1*(k q.1).weightDeriv t p q.2
  | _,_,.split d _,.split _ _,.shared _ k,p,q =>
      if p.1 = q.1 then
        d.factorDeriv t p.1*(k p.1).weight t p.2 q.2 + d.factor t p.1*(k p.1).weightDeriv t p.2 q.2
      else 0

private theorem hasDerivAt_factor_of_probability (d : ActivationDecision) (t : ℝ)
    (hd : HasDerivAt d.probability (d.probabilityDeriv t) t) (b : Bool) :
    HasDerivAt (fun x ↦ d.factor x b) (d.factorDeriv t b) t := by
  cases b
  · exact hd.const_sub 1
  · exact hd

theorem hasDerivAt_weight {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t : ℝ) (hu : u.HasDerivs t) (hv : v.HasDerivs t)
    (p : History n) (q : History m) :
    HasDerivAt (fun x ↦ c.weight x p q) (c.weightDeriv t p q) t := by
  induction c with
  | empty => exact hasDerivAt_const t (1 : ℝ)
  | left k ih =>
      simpa only [weight,atCoordinate,Coupling.weight,weightDeriv] using
        (hasDerivAt_factor_of_probability _ t hu.1 p.1).mul (ih p.1 (hu.2 p.1) hv p.2 q)
  | right k ih =>
      simpa only [weight,atCoordinate,Coupling.weight,weightDeriv] using
        (hasDerivAt_factor_of_probability _ t hv.1 q.1).mul (ih q.1 hu (hv.2 q.1) p q.2)
  | shared h k ih =>
      change HasDerivAt (fun x ↦ if p.1 = q.1 then _ else 0) (if p.1 = q.1 then _ else 0) t
      by_cases hp : p.1 = q.1
      · simp only [if_pos hp]
        exact (hasDerivAt_factor_of_probability _ t hu.1 p.1).mul
          (ih p.1 (hu.2 p.1) (hv.2 p.1) p.2 q.2)
      · simp only [if_neg hp]
        exact hasDerivAt_const t (0 : ℝ)

theorem sum_weightDeriv_right {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t : ℝ) (hu : u.HasDerivs t) (hv : v.HasDerivs t)
    (p : History n) :
    (∑ q : History m, c.weightDeriv t p q) = u.weightDeriv t p := by
  have h := HasDerivAt.sum (u := Finset.univ) fun q _ ↦ c.hasDerivAt_weight t hu hv p q
  have hEq : (fun x : ℝ ↦ ∑ q : History m, c.weight x p q) = fun x ↦ u.weight x p :=
    funext fun x ↦ c.sum_weight_right x p
  rw [hEq] at h
  exact h.unique (ActivationDecisionTree.hasDerivAt_weight u t hu p)

theorem sum_weightDeriv_left {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t : ℝ) (hu : u.HasDerivs t) (hv : v.HasDerivs t)
    (q : History m) :
    (∑ p : History n, c.weightDeriv t p q) = v.weightDeriv t q := by
  have h := HasDerivAt.sum (u := Finset.univ) fun p _ ↦ c.hasDerivAt_weight t hu hv p q
  have hEq : (fun x : ℝ ↦ ∑ p : History n, c.weight x p q) = fun x ↦ v.weight x q :=
    funext fun x ↦ c.sum_weight_left x q
  rw [hEq] at h
  exact h.unique (ActivationDecisionTree.hasDerivAt_weight v t hv q)

/-- The accumulated relative score counts a common Bernoulli node once. -/
def score (t : ℝ) : {n m : ℕ} → {u : ActivationDecisionTree n} → {v : ActivationDecisionTree m} →
    UniformCoupling u v → History n → History m → ℝ
  | _,_,_,_,.empty,_,_ => 0
  | _,_,.split d _,_,.left k,p,q => d.relativeScore t+(k p.1).score t p.2 q
  | _,_,_,.split d _,.right k,p,q => d.relativeScore t+(k q.1).score t p q.2
  | _,_,.split d _,.split _ _,.shared _ k,p,q =>
      if p.1 = q.1 then d.relativeScore t+(k p.1).score t p.2 q.2 else 0

/-- Sum of path probabilities with one differentiated decision omitted. -/
def droppedWeight (t : ℝ) : {n m : ℕ} → {u : ActivationDecisionTree n} → {v : ActivationDecisionTree m} →
    UniformCoupling u v → History n → History m → ℝ
  | _,_,_,_,.empty,_,_ => 0
  | _,_,.split d _,_,.left k,p,q =>
      (k p.1).weight t p.2 q+d.factor t p.1*(k p.1).droppedWeight t p.2 q
  | _,_,_,.split d _,.right k,p,q =>
      (k q.1).weight t p q.2+d.factor t q.1*(k q.1).droppedWeight t p q.2
  | _,_,.split d _,.split _ _,.shared _ k,p,q =>
      if p.1 = q.1 then
        (k p.1).weight t p.2 q.2+d.factor t p.1*(k p.1).droppedWeight t p.2 q.2
      else 0

private theorem factor_nonneg_of_probability (d : ActivationDecision) (t : ℝ) (b : Bool)
    (h₀ : 0 ≤ d.probability t) (h₁ : d.probability t ≤ 1) : 0 ≤ d.factor t b := by
  cases b
  · exact sub_nonneg.mpr h₁
  · exact h₀

private theorem abs_factorDeriv_of_score (d : ActivationDecision) (t E : ℝ) (b : Bool)
    (h₀ : 0 ≤ d.probability t) (h₁ : d.probability t ≤ 1) (hs : 0 ≤ d.relativeScore t)
    (hD : |d.probabilityDeriv t| ≤ d.relativeScore t*(d.probability t*(1-d.probability t))+E) :
    |d.factorDeriv t b| ≤ d.factor t b*d.relativeScore t+E := by
  have hAbs : |d.factorDeriv t b| = |d.probabilityDeriv t| := by
    cases b <;> simp only [ActivationDecision.factorDeriv,abs_neg]
  have h : d.probability t*(1-d.probability t) ≤ d.factor t b := by
    cases b
    · exact mul_le_of_le_one_left (sub_nonneg.mpr h₁) h₁
    · exact mul_le_of_le_one_right h₀ (sub_le_self _ h₀)
  rw [hAbs,mul_comm (d.factor t b)]
  exact hD.trans (add_le_add_right (mul_le_mul_of_nonneg_left h hs) E)

theorem weight_nonneg {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t E : ℝ)
    (hu : u.ScoreBound (fun _ ↦ E) t) (hv : v.ScoreBound (fun _ ↦ E) t)
    (p : History n) (q : History m) : 0 ≤ c.weight t p q := by
  induction c with
  | empty => exact zero_le_one
  | left k ih =>
      simp only [weight,atCoordinate,Coupling.weight]
      exact mul_nonneg (factor_nonneg_of_probability _ t _ hu.1 hu.2.1)
        (ih p.1 (hu.2.2.2.2 p.1) hv p.2 q)
  | right k ih =>
      simp only [weight,atCoordinate,Coupling.weight]
      exact mul_nonneg (factor_nonneg_of_probability _ t _ hv.1 hv.2.1)
        (ih q.1 hu (hv.2.2.2.2 q.1) p q.2)
  | shared h k ih =>
      simp only [weight,atCoordinate,Coupling.weight]
      split
      · exact mul_nonneg (factor_nonneg_of_probability _ t _ hu.1 hu.2.1)
          (ih p.1 (hu.2.2.2.2 p.1) (hv.2.2.2.2 p.1) p.2 q.2)
      · exact le_rfl

theorem score_le_marginal_scores {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t E : ℝ)
    (hu : u.ScoreBound (fun _ ↦ E) t) (hv : v.ScoreBound (fun _ ↦ E) t)
    (p : History n) (q : History m) :
    c.score t p q ≤ u.score t p+v.score t q := by
  induction c with
  | empty => simp [score,ActivationDecisionTree.score]
  | left k ih =>
      simp only [score,ActivationDecisionTree.score]
      have h := ih p.1 (hu.2.2.2.2 p.1) hv p.2 q
      linarith only [h]
  | right k ih =>
      simp only [score,ActivationDecisionTree.score]
      have h := ih q.1 hu (hv.2.2.2.2 q.1) p q.2
      linarith only [h]
  | shared h k ih =>
      by_cases hp : p.1 = q.1
      · simp only [score,ActivationDecisionTree.score,if_pos hp,← hp,if_true]
        have hScore := ih p.1 (hu.2.2.2.2 p.1) (hv.2.2.2.2 p.1) p.2 q.2
        linarith only [hScore,hv.2.2.1]
      · simp only [score,if_neg hp]
        exact add_nonneg (ActivationDecisionTree.score_nonneg _ (fun _ ↦ E) t hu p)
          (ActivationDecisionTree.score_nonneg _ (fun _ ↦ E) t hv q)

private theorem abs_deriv_twoFactors
    {a b a' b' s S E R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : |a'| ≤ a*s+E) (hb' : |b'| ≤ b*S+E*R) :
    |a'*b+a*b'| ≤ (a*b)*(s+S)+E*(b+a*R) := by
  calc
    _ ≤ |a'*b|+|a*b'| := abs_add_le _ _
    _ ≤ (a*s+E)*b+a*(b*S+E*R) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg ha]
      exact add_le_add (mul_le_mul_of_nonneg_right ha' hb) (mul_le_mul_of_nonneg_left hb' ha)
    _ = _ := by ring

theorem abs_weightDeriv_le {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t E : ℝ)
    (hu : u.ScoreBound (fun _ ↦ E) t) (hv : v.ScoreBound (fun _ ↦ E) t)
    (p : History n) (q : History m) :
    |c.weightDeriv t p q| ≤ c.weight t p q*c.score t p q+E*c.droppedWeight t p q := by
  induction c with
  | empty => simp [weightDeriv,weight,atCoordinate,Coupling.weight,score,droppedWeight]
  | left k ih =>
      simp only [weight,atCoordinate,Coupling.weight,weightDeriv,score,droppedWeight]
      exact abs_deriv_twoFactors (factor_nonneg_of_probability _ t _ hu.1 hu.2.1)
        ((k p.1).weight_nonneg t E (hu.2.2.2.2 p.1) hv p.2 q)
        (abs_factorDeriv_of_score _ t E _ hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1)
        (ih p.1 (hu.2.2.2.2 p.1) hv p.2 q)
  | right k ih =>
      simp only [weight,atCoordinate,Coupling.weight,weightDeriv,score,droppedWeight]
      exact abs_deriv_twoFactors (factor_nonneg_of_probability _ t _ hv.1 hv.2.1)
        ((k q.1).weight_nonneg t E hu (hv.2.2.2.2 q.1) p q.2)
        (abs_factorDeriv_of_score _ t E _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1)
        (ih q.1 hu (hv.2.2.2.2 q.1) p q.2)
  | shared h k ih =>
      by_cases hp : p.1 = q.1
      · simp only [weight,atCoordinate,Coupling.weight,weightDeriv,score,droppedWeight,if_pos hp]
        exact abs_deriv_twoFactors (factor_nonneg_of_probability _ t _ hu.1 hu.2.1)
          ((k p.1).weight_nonneg t E (hu.2.2.2.2 p.1) (hv.2.2.2.2 p.1) p.2 q.2)
          (abs_factorDeriv_of_score _ t E _ hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1)
          (ih p.1 (hu.2.2.2.2 p.1) (hv.2.2.2.2 p.1) p.2 q.2)
      · simp only [weight,atCoordinate,Coupling.weight,weightDeriv,score,droppedWeight,if_neg hp,abs_zero,mul_zero,
          zero_add,le_refl]

private theorem sum_history_succ {n : ℕ} (f : History (n+1) → ℝ) :
    (∑ p : History (n+1), f p) = ∑ b : Bool, ∑ q : History n, f (b,q) := Fintype.sum_prod_type f

private theorem sum_factors (d : ActivationDecision) (t : ℝ) :
    (∑ b : Bool, d.factor t b) = 1 := by
  simp [Fintype.sum_bool,ActivationDecision.factor]

theorem sum_weight {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t : ℝ) :
    (∑ p : History n, ∑ q : History m, c.weight t p q) = 1 := by
  simp only [c.sum_weight_right]
  exact ActivationDecisionTree.sum_weight u t

theorem sum_droppedWeight_le {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t E : ℝ)
    (hu : u.ScoreBound (fun _ ↦ E) t) (hv : v.ScoreBound (fun _ ↦ E) t) :
    (∑ p : History n, ∑ q : History m, c.droppedWeight t p q) ≤ 2*((n : ℝ)+(m : ℝ)) := by
  induction c with
  | empty => simp [droppedWeight]
  | @left n m d next u k ih =>
      rw [sum_history_succ]
      have hEach (b : Bool) :
          (∑ p : History n, ∑ q : History m, (UniformCoupling.left (d := d) k).droppedWeight t (b,p) q) ≤
            1+d.factor t b*(2*((n : ℝ)+(m : ℝ))) := by
        simp only [droppedWeight,Finset.sum_add_distrib,← Finset.mul_sum]
        rw [(k b).sum_weight t]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (ih b (hu.2.2.2.2 b) hv)
          (factor_nonneg_of_probability _ t _ hu.1 hu.2.1)) _
      refine (Finset.sum_le_sum fun b _ ↦ hEach b).trans_eq ?_
      rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_factors,one_mul,Nat.cast_succ]
      norm_num [Fintype.sum_bool]
      ring
  | @right n m d next u k ih =>
      rw [Finset.sum_comm,sum_history_succ]
      have hEach (b : Bool) :
          (∑ q : History m, ∑ p : History n, (UniformCoupling.right (d := d) k).droppedWeight t p (b,q)) ≤
            1+d.factor t b*(2*((n : ℝ)+(m : ℝ))) := by
        simp only [droppedWeight,Finset.sum_add_distrib,← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun q p ↦ (k b).weight t p q),
          (k b).sum_weight t,Finset.sum_comm (f := fun q p ↦ (k b).droppedWeight t p q)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (ih b hu (hv.2.2.2.2 b))
          (factor_nonneg_of_probability _ t _ hv.1 hv.2.1)) _
      refine (Finset.sum_le_sum fun b _ ↦ hEach b).trans_eq ?_
      rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_factors,one_mul,Nat.cast_succ]
      norm_num [Fintype.sum_bool]
      ring
  | @shared n m d e next next' h k ih =>
      rw [sum_history_succ]
      have hEach (b : Bool) :
          (∑ p : History n, ∑ q : History (m+1),
            (UniformCoupling.shared h k).droppedWeight t (b,p) q) ≤
            1+d.factor t b*(2*((n : ℝ)+(m : ℝ))) := by
        have hPair (p : History n) :
            (∑ q : History (m+1), (UniformCoupling.shared h k).droppedWeight t (b,p) q) =
              (∑ q : History m, ((k b).weight t p q+d.factor t b*(k b).droppedWeight t p q)) := by
          rw [sum_history_succ]
          cases b <;> simp [droppedWeight,Fintype.sum_bool]
        simp_rw [hPair,Finset.sum_add_distrib,← Finset.mul_sum]
        rw [(k b).sum_weight t]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (ih b (hu.2.2.2.2 b) (hv.2.2.2.2 b))
          (factor_nonneg_of_probability _ t _ hu.1 hu.2.1)) _
      refine (Finset.sum_le_sum fun b _ ↦ hEach b).trans ?_
      rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_factors,one_mul,Nat.cast_succ,Nat.cast_succ]
      norm_num [Fintype.sum_bool]
      linarith

theorem droppedWeight_nonneg {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t E : ℝ)
    (hu : u.ScoreBound (fun _ ↦ E) t) (hv : v.ScoreBound (fun _ ↦ E) t)
    (p : History n) (q : History m) : 0 ≤ c.droppedWeight t p q := by
    induction c with
    | empty => exact le_rfl
    | left k ih =>
        rw [droppedWeight]
        exact add_nonneg ((k p.1).weight_nonneg t E (hu.2.2.2.2 p.1) hv p.2 q)
          (mul_nonneg (factor_nonneg_of_probability _ t _ hu.1 hu.2.1)
            (ih p.1 (hu.2.2.2.2 p.1) hv p.2 q))
    | right k ih =>
        rw [droppedWeight]
        exact add_nonneg ((k q.1).weight_nonneg t E hu (hv.2.2.2.2 q.1) p q.2)
          (mul_nonneg (factor_nonneg_of_probability _ t _ hv.1 hv.2.1)
            (ih q.1 hu (hv.2.2.2.2 q.1) p q.2))
    | shared h k ih =>
        rw [droppedWeight]
        split
        · exact add_nonneg ((k p.1).weight_nonneg t E (hu.2.2.2.2 p.1) (hv.2.2.2.2 p.1) p.2 q.2)
            (mul_nonneg (factor_nonneg_of_probability _ t _ hu.1 hu.2.1)
              (ih p.1 (hu.2.2.2.2 p.1) (hv.2.2.2.2 p.1) p.2 q.2))
        · exact le_rfl

theorem sum_abs_deriv_mul_le {n m : ℕ} {u : ActivationDecisionTree n} {v : ActivationDecisionTree m}
    (c : UniformCoupling u v) (t E M : ℝ) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hu : u.ScoreBound (fun _ ↦ E) t) (hv : v.ScoreBound (fun _ ↦ E) t)
    (F : History n → History m → ℝ) (hF₀ : ∀ p q, 0 ≤ F p q) (hF : ∀ p q, F p q ≤ M) :
    (∑ p : History n, ∑ q : History m, |c.weightDeriv t p q| * F p q) ≤
      (∑ p : History n, ∑ q : History m, c.weight t p q*c.score t p q*F p q) +
        E*M*(2*((n : ℝ)+(m : ℝ))) := by
  have hEach (p : History n) (q : History m) :
      |c.weightDeriv t p q| * F p q ≤
        c.weight t p q*c.score t p q*F p q+E*M*c.droppedWeight t p q := by
    refine (mul_le_mul_of_nonneg_right (c.abs_weightDeriv_le t E hu hv p q) (hF₀ p q)).trans ?_
    rw [add_mul,show E*M*c.droppedWeight t p q = (E*c.droppedWeight t p q)*M by ring]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hF p q)
      (mul_nonneg hE (c.droppedWeight_nonneg t E hu hv p q))) _
  calc
    _ ≤ ∑ p : History n, ∑ q : History m, (c.weight t p q*c.score t p q*F p q +
        E*M*c.droppedWeight t p q) := Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hEach p q
    _ = _ + E*M*(∑ p : History n, ∑ q : History m, c.droppedWeight t p q) := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (c.sum_droppedWeight_le t E hu hv)
      (mul_nonneg hE hM)) _

end UniformCoupling
end FixedMass.ActivationDecisionTree
