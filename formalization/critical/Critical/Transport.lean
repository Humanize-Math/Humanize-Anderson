import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Appendix T, linear boundary problem. Normalize the block quantities by
(s_i/s₀)^(1/4), the third cumulant additionally by g⁻² and the covariance
by g⁻¹. The inequalities here use uniform numerical upper bounds on the
geometric ratios. The small parameter a absorbs Aₙ g and the fixed losses.
No constant in the conclusion depends on the number of blocks.
-/
noncomputable section
namespace Critical.Transport

private theorem forward {J : ℕ} {u : ℕ → ℝ} {M : ℝ} (h₀ : u 0 ≤ M)
    (hstep : ∀ i < J, u (i+1) ≤ u i / 2 + M/2) : ∀ i ≤ J, u i ≤ M := by
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih => linarith [ih (Nat.le_of_succ_le hi), hstep i hi]

private theorem backward {J : ℕ} {u : ℕ → ℝ} {M : ℝ} (hJ : u J ≤ M)
    (hstep : ∀ i < J, u i ≤ u (i+1) / 2 + M/2) : ∀ i ≤ J, u i ≤ M := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact hJ
  | of_succ i hi ih => linarith [hstep i hi, ih]

/-- M is the sum of the mass and kinetic terms, F the complementary mean,
U the third cumulant and B the covariance. P is the initial parameter size.
The two directions of recursion have opposite boundary conditions. -/
structure Blocks (J : ℕ) (a K L E : ℝ) where
  M : ℕ → ℝ
  F : ℕ → ℝ
  U : ℕ → ℝ
  B : ℕ → ℝ
  D : ℕ → ℝ
  P : ℝ
  H : ℝ
  parameter : 0 ≤ P
  size : 0 ≤ H
  massEnd : M J = 0
  covEnd : B J = 0
  mass : ∀ i < J, M i ≤ M (i+1)/2 + 2*a*H
  mean : ∀ i < J, F (i+1) ≤ F i/2 + a*H
  third : ∀ i < J, U (i+1) ≤ U i/2 + a*H
  cov : ∀ i < J, B i ≤ B (i+1)/2 + a*(U i + a*H + M i + F i)
  initialThird : U 0 ≤ a*H
  initialMean : F 0 ≤ K*M 0 + P/4
  initialParam : P ≤ K*(M 0 + B 0) + P/4
  contract : ∀ i < J, D (i+1) ≤ H/4 + L*(M (i+1) + B i + F i)
  envelope : H ≤ K*(P+E) ∨ ∃ i < J, H ≤ D (i+1)

structure Small (a K L : ℝ) : Prop where
  pos : 0 ≤ a
  fixed : 1 ≤ K
  loss : 0 ≤ L
  small : K*a ≤ 1/100
  boundary : K^2*a ≤ 1/100
  contraction : L*K*a ≤ 1/100

namespace Blocks
variable {J : ℕ} {a K L E : ℝ} (b : Blocks J a K L E) (s : Small a K L)

include s

theorem mass_bound : ∀ i ≤ J, b.M i ≤ 4*a*b.H := by
  have ha := s.pos
  have hh := b.size
  exact backward (by rw [b.massEnd]; positivity) fun i hi => by linarith [b.mass i hi]

theorem third_bound : ∀ i ≤ J, b.U i ≤ 2*a*b.H := by
  have hp := mul_nonneg s.pos b.size
  exact forward (by linarith [b.initialThird]) fun i hi => by linarith [b.third i hi]

theorem mean_pre : ∀ i ≤ J, b.F i ≤ 4*K*a*b.H + b.P/4 := by
  have hk := s.fixed
  have hm := mul_le_mul_of_nonneg_left (b.mass_bound s 0 (Nat.zero_le J))
    (show 0 ≤ K by linarith)
  refine forward (by linarith [b.initialMean]) ?_
  intro i hi
  have hp := mul_nonneg s.pos b.size
  have hK := mul_le_mul_of_nonneg_right hk hp
  linarith [b.mean i hi,b.parameter]

theorem cov_pre : ∀ i ≤ J, b.B i ≤ 22*K*a^2*b.H + a*b.P/2 := by
  have hk := s.fixed
  have hk' : 0 ≤ K := by linarith
  have ha := s.pos
  have hp := b.parameter
  have hh := b.size
  refine backward (by rw [b.covEnd]; positivity) ?_
  intro i hi
  have ht := b.third_bound s i hi.le
  have hm := b.mass_bound s i hi.le
  have hf := b.mean_pre s i hi.le
  have hu := mul_le_mul_of_nonneg_right hk (mul_nonneg ha hh)
  have he : b.U i + a*b.H + b.M i + b.F i ≤ 11*K*a*b.H + b.P/4 := by
    linarith
  linarith [b.cov i hi, mul_le_mul_of_nonneg_left he ha]

theorem param_bound : b.P ≤ 10*K*a*b.H := by
  have ha := s.pos
  have hk : 0 ≤ K := zero_le_one.trans s.fixed
  have hm := mul_le_mul_of_nonneg_left (b.mass_bound s 0 (Nat.zero_le J)) hk
  have hb := mul_le_mul_of_nonneg_left (b.cov_pre s 0 (Nat.zero_le J)) hk
  have hp := mul_le_mul_of_nonneg_right s.small b.parameter
  have hh := mul_nonneg (mul_nonneg hk ha) b.size
  have hc := mul_le_mul_of_nonneg_right s.small hh
  linarith only [hm,hb,hp,hh,hc,b.initialParam]

theorem mean_bound (i : ℕ) (hi : i ≤ J) : b.F i ≤ 7*K*a*b.H := by
  linarith [b.mean_pre s i hi,b.param_bound s,b.parameter]

theorem cov_bound (i : ℕ) (hi : i ≤ J) : b.B i ≤ 27*K*a^2*b.H := by
  linarith [b.cov_pre s i hi, mul_le_mul_of_nonneg_left (b.param_bound s) s.pos]

theorem tangent (i : ℕ) (hi : i < J) : b.D (i+1) ≤ b.H/2 := by
  have hp := mul_nonneg s.pos b.size
  have hu := mul_le_mul_of_nonneg_right s.fixed hp
  have hb := mul_le_mul_of_nonneg_right s.small hp
  have he : b.M (i+1) + b.B i + b.F i ≤ 12*K*a*b.H := by
    linarith only [hp,hu,hb,b.mass_bound s (i+1) hi,b.mean_bound s i hi.le,b.cov_bound s i hi.le]
  linarith only [b.contract i hi, mul_le_mul_of_nonneg_left he s.loss,
    mul_le_mul_of_nonneg_right s.contraction b.size,b.size]

theorem uniform (hE : 0 ≤ E) : b.H ≤ 2*K*E := by
  have hk : 0 ≤ K := zero_le_one.trans s.fixed
  rcases b.envelope with h | ⟨i,hi,h⟩
  · linarith only [h, b.size, mul_le_mul_of_nonneg_left (b.param_bound s) hk,
      mul_le_mul_of_nonneg_right s.boundary b.size]
  · linarith [b.tangent s i hi,mul_nonneg hk hE]

end Blocks

/-- Injectivity at zero cutoff velocity gives solvability at unit
velocity. The argument works for both three and twelve terminal equations. -/
theorem boundary_solve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : ℝ × V →ₗ[ℝ] V)
    {J : ℕ} {a K L R : ℝ} (s : Small a K L)
    (est : ∀ t x, T (t,x) = 0 → ∃ b : Blocks J a K L (|t| * R), ‖x‖ ≤ b.P) :
    ∃! x, T (1,x) = 0 := by
  let A := T.comp (LinearMap.inr ℝ ℝ V)
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    obtain ⟨b,hb⟩ := est 0 x hx
    have hu := b.uniform s (by simp)
    have hz := le_antisymm (hu.trans_eq (by simp : 2*K*(|(0:ℝ)| * R) = 0)) b.size
    have hp := b.param_bound s
    rw [hz,mul_zero] at hp
    exact norm_le_zero_iff.mp (hb.trans hp)
  have hs : Function.Surjective A := LinearMap.injective_iff_surjective.mp hi
  obtain ⟨x,hx⟩ := hs (-T (1,0))
  have he (y : V) : T (1,y) = T (1,0) + A y := by
    change T (1,y) = T (1,0) + T (0,y)
    rw [← map_add]
    simp
  refine ⟨x, by change T (1,x) = 0; rw [he,hx,add_neg_cancel], ?_⟩
  intro y hy
  apply hi
  rw [he] at hy
  rw [hx]
  exact eq_neg_of_add_eq_zero_right hy
end Critical.Transport
