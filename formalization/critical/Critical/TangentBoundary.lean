import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two-sided scalar recursions in (T:blocks). The weights are
Wᵢ = (s₀/sᵢ)^Γ, dᵢ = Bᵢ⁻² and b = B⁻¹. The coefficient a is the
original forcing and A is its enlargement before fixing θ and χ. -/
noncomputable section
namespace Critical.Tangent
open Finset
set_option maxHeartbeats 630000

structure Budget where
  J : ℕ
  W : ℕ → ℝ
  d : ℕ → ℝ
  g : ℝ
  a : ℝ
  A : ℝ
  C : ℝ
  R : ℝ
  b : ℝ
  ζ : ℝ
  ε : ℝ
  origin : W 0 = 1
  weight : ∀ i ≤ J, 0 < W i
  shrink : ∀ i < J, 2*W (i+1) ≤ W i
  scale : ∀ i < J, d i ∈ Set.Icc (0:ℝ) 1
  coupling : 0 < g
  factor : 0 ≤ a
  large : 1 ≤ A
  enlarge : a ≤ A
  constant : 0 ≤ C
  loss : 0 ≤ R
  step : 0 ≤ b
  seed : 0 ≤ ζ
  initial : 0 ≤ ε
  forward : ∀ i < J, 2*C*d i*W i ≤ W (i+1)
  force : ∀ i < J, a*W i ≤ A*W (i+1)
  perturb : 5*ε+C*g ≤ 1/2
  absorb : 184*(1+C)*A*g ≤ 1
  contract : ∀ i < J,
    (R*(b+110*A^2*g^2) + C*(4*A*g+d i*(48*A*g)) + a*ζ)*W i ≤ W (i+1)/2

structure Series where
  m : ℕ → ℝ
  z : ℕ → ℝ
  v : ℕ → ℝ
  F : ℕ → ℝ
  U : ℕ → ℝ
  D : ℕ → ℝ

def expense (μ t u : ℝ) := |μ|+|t|+|u|

theorem expense_nonneg (μ t u : ℝ) : 0 ≤ expense μ t u := by unfold expense; positivity

variable (p : Budget) (s : Series)

def peak := (range (p.J+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  (fun i => s.D i / p.W i)

def height (L μ t u : ℝ) := L + expense μ t u + peak p s

structure Blocks (L μ t u : ℝ) : Prop where
  input : 0 ≤ L
  nonneg : ∀ i ≤ p.J, 0 ≤ s.D i ∧ 0 ≤ s.U i ∧ 0 ≤ s.F i
  first : s.D 0 ≤ p.C*(L + expense μ t u)
  mass : |s.m 0+μ| ≤ p.ε*expense μ t u
  field : |s.z 0-u| + s.F 0 ≤ p.A*p.g*L + p.ε*expense μ t u
  third : s.U 0 ≤ p.A*p.g^3*(L + expense μ t u)
  variance : |s.v 0-p.g*t| ≤ p.ε*p.g*|t| + p.C*p.g^2*(|μ|+|u|)
  back : ∀ i < p.J,
    |s.m i| ≤ p.d i*|s.m (i+1)| + p.a*p.g*(p.W i*height p s L μ t u) ∧
    |s.z i| ≤ |s.z (i+1)| + p.a*p.g*(p.W i*height p s L μ t u)
  forth : ∀ i < p.J,
    s.F (i+1) ≤ p.C*p.d i*s.F i + p.a*p.g*(p.W i*height p s L μ t u) ∧
    s.U (i+1) ≤ p.C*p.d i*s.U i + p.a*p.g^3*(p.W i*height p s L μ t u)
  cov : ∀ i < p.J, |s.v i - s.v (i+1)| ≤ p.a*(s.U i +
    p.g^3*(p.W i*height p s L μ t u) + p.g^2*(|s.m i|+|s.z i|+s.F i))
  move : ∀ i < p.J, s.D (i+1) ≤ p.R*(p.b*s.D i + |s.v i|/p.g) +
    p.C*(|s.m (i+1)|+|s.z (i+1)|+p.d i*s.F i) + p.a*p.ζ*(p.W i*height p s L μ t u)

structure Terminal : Prop where
  m : s.m p.J = 0
  z : s.z p.J = 0
  v : s.v p.J = 0

namespace Budget

theorem positive : 0 < p.A := zero_lt_one.trans_le p.large

theorem unit : p.A*p.g ≤ 1 := by
  have ha := mul_pos p.positive p.coupling
  linarith only [p.absorb,mul_nonneg p.constant ha.le,ha]

theorem eps : p.ε ≤ 1/2 := by
  linarith only [p.perturb,p.initial,mul_nonneg p.constant p.coupling.le]

theorem backward (f : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K) (hend : f p.J = 0)
    (h : ∀ i < p.J, f i ≤ f (i+1) + K*p.W i) :
    ∀ i ≤ p.J, f i ≤ 2*K*p.W i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [hend]
    exact mul_nonneg (by positivity) (p.weight _ le_rfl).le
  | of_succ i hi ih =>
    linarith only [h i hi,ih,mul_le_mul_of_nonneg_left (p.shrink i hi) hk]

theorem advance (f : ℕ → ℝ) {K E : ℝ} (hk : 0 ≤ K) (he : 0 ≤ E)
    (hstart : f 0 ≤ p.A*K+E)
    (h : ∀ i < p.J, f (i+1) ≤ p.C*p.d i*f i + p.a*p.W i*K) :
    ∀ i ≤ p.J, f i ≤ (2*p.A*K+E)*p.W i := by
  intro i hi
  induction i with
  | zero =>
    rw [p.origin,mul_one]
    linarith only [hstart,mul_nonneg p.positive.le hk]
  | succ i ih =>
    have hd := (p.scale i hi).1
    have hc := p.constant
    have ha := p.positive
    have hu := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) (mul_nonneg hc hd)
    have hv := mul_le_mul_of_nonneg_right (p.forward i hi)
      (by positivity : 0 ≤ 2*p.A*K+E)
    linarith only [h i hi,hu,hv,mul_le_mul_of_nonneg_right (p.force i hi) hk,
      mul_nonneg he (p.weight (i+1) hi).le]

end Budget

namespace Blocks
variable {p s} {L μ t u : ℝ} (h : Blocks p s L μ t u)

theorem le_peak (i : ℕ) (hi : i ≤ p.J) : s.D i ≤ peak p s * p.W i :=
  (div_le_iff₀ (p.weight i hi)).mp
    (Finset.le_sup' (fun i => s.D i / p.W i) (mem_range.mpr (Nat.lt_succ.mpr hi)))

include h

theorem peak_nonneg : 0 ≤ peak p s := by
  have hh := le_peak (p := p) (s := s) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at hh
  exact (h.nonneg 0 (Nat.zero_le _)).1.trans hh

theorem input_bound : L + expense μ t u ≤ height p s L μ t u :=
  le_add_of_nonneg_right h.peak_nonneg

theorem base : L ≤ height p s L μ t u :=
  (le_add_of_nonneg_right (expense_nonneg _ _ _)).trans h.input_bound

theorem positive : 0 ≤ height p s L μ t u := h.input.trans h.base

theorem f_bound (i : ℕ) (hi : i ≤ p.J) :
    s.F i ≤ (2*p.A*p.g*height p s L μ t u + p.ε*expense μ t u)*p.W i := by
  have h₀ : s.F 0 ≤ p.A*(p.g*height p s L μ t u)+p.ε*expense μ t u := by
    rw [← mul_assoc]
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans h.field).trans
      (add_le_add (mul_le_mul_of_nonneg_left h.base (mul_pos p.positive p.coupling).le) le_rfl)
  rw [mul_assoc (2*p.A)]
  apply p.advance _ (mul_nonneg p.coupling.le h.positive)
    (mul_nonneg p.initial (expense_nonneg _ _ _)) h₀ _ i hi
  intro k hk
  exact (h.forth k hk).1.trans_eq (by ring)

theorem u_bound (i : ℕ) (hi : i ≤ p.J) :
    s.U i ≤ 2*p.A*p.g^3*height p s L μ t u*p.W i := by
  have h₀ : s.U 0 ≤ p.A*(p.g^3*height p s L μ t u)+0 := by
    rw [add_zero,← mul_assoc]
    exact h.third.trans (mul_le_mul_of_nonneg_left h.input_bound
      (mul_nonneg p.positive.le (pow_nonneg p.coupling.le _)))
  rw [mul_assoc (2*p.A),← add_zero (2*p.A*_)]
  apply p.advance _ (mul_nonneg (pow_nonneg p.coupling.le 3) h.positive)
    le_rfl h₀ _ i hi
  intro k hk
  exact (h.forth k hk).2.trans_eq (by ring)

variable (z : Terminal p s)
include z

theorem mz_bound (i : ℕ) (hi : i ≤ p.J) :
    |s.m i| + |s.z i| ≤ 4*p.A*p.g*height p s L μ t u*p.W i := by
  have hk := mul_nonneg (mul_pos p.positive p.coupling).le h.positive
  have hh := p.backward (fun j => |s.m j|+|s.z j|)
    (show 0 ≤ 2*(p.A*p.g*height p s L μ t u) by positivity)
    (by simp [z.m,z.z]) (by
      intro j hj
      have hb := h.back j hj
      have he := mul_le_of_le_one_left (abs_nonneg (s.m (j+1))) (p.scale j hj).2
      have hw := mul_le_mul_of_nonneg_right p.enlarge
        (mul_nonneg p.coupling.le (mul_nonneg (p.weight j hj.le).le h.positive))
      dsimp only
      linarith only [hb.1,hb.2,he,hw]) i hi
  exact hh.trans_eq (by ring)

end Blocks
end Critical.Tangent
