import FixedMass.Model
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Bounded mass readout from a real kernel, §14

The algebra is noncommutative. The interpolation argument uses a finite
identity for consecutive resolvents, so it needs no infinite series. The
inverse used by the observable is controlled by its imaginary part.
-/

noncomputable section
namespace Critical.Readout
open Finset MeasureTheory
open scoped InnerProductSpace NNReal

section Wood
variable {R : Type*} [NormedRing R] {W D X Y : R} {A B : ℝ}

def wood (D X : R) : R := D - D * Ring.inverse (X + D) * D

/-- Equation (wood). D is W⁻¹. -/
theorem wood_identity (hWD : W*D = 1) (hDW : D*W = 1)
    (hu : IsUnit (X+D)) :
    IsUnit (1+W*X) ∧ X * Ring.inverse (1+W*X) = wood D X := by
  have he : 1+W*X = W*(X+D) := by rw [mul_add, hWD, add_comm]
  have hw : IsUnit W := ⟨⟨W,D,hWD,hDW⟩, rfl⟩
  have hv : IsUnit (1+W*X) := he.symm ▸ hw.mul hu
  have hd : wood D X * (1+W*X) = X := by
    rw [he, ← mul_assoc, wood, sub_mul, mul_assoc (D * _) D W, hDW, mul_one, sub_mul,
      one_mul, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, add_sub_cancel_right]
  refine ⟨hv, ?_⟩
  calc
    _ = (wood D X * (1+W*X)) * Ring.inverse (1+W*X) := by rw [hd]
    _ = _ := by rw [mul_assoc, Ring.mul_inverse_cancel _ hv, mul_one]

private theorem middle_bound (hd : ‖D‖ ≤ A)
    (ht : ‖Ring.inverse (X+D)‖ ≤ B) : ‖D*Ring.inverse (X+D)‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul hd ht (norm_nonneg _) ((norm_nonneg _).trans hd))

theorem wood_bound (hd : ‖D‖ ≤ A) (ht : ‖Ring.inverse (X+D)‖ ≤ B) :
    ‖wood D X‖ ≤ A + A^2*B := by
  have ab := middle_bound hd ht
  refine (norm_sub_le _ _).trans (add_le_add hd ?_)
  refine (norm_mul_le _ _).trans ((mul_le_mul ab hd (norm_nonneg _)
      ((norm_nonneg _).trans ab)).trans_eq ?_)
  ring

theorem wood_difference (hx : IsUnit (X+D)) (hy : IsUnit (Y+D)) :
    wood D X - wood D Y =
      D*Ring.inverse (Y+D) * (X-Y) * (Ring.inverse (X+D)*D) := by
  have h : Ring.inverse (Y+D) - Ring.inverse (X+D) =
      Ring.inverse (Y+D) * (X-Y) * Ring.inverse (X+D) := by
    rw [show X-Y = X+D-(Y+D) by abel, mul_sub, sub_mul,
      Ring.inverse_mul_cancel _ hy, mul_assoc, Ring.mul_inverse_cancel _ hx, mul_one, one_mul]
  calc
    _ = D*(Ring.inverse (Y+D) - Ring.inverse (X+D))*D := by
      rw [wood, wood, mul_sub, sub_mul]
      abel
    _ = _ := by rw [h]; simp only [mul_assoc]

theorem wood_lipschitz (hd : ‖D‖ ≤ A) (hx : IsUnit (X+D)) (hy : IsUnit (Y+D))
    (htx : ‖Ring.inverse (X+D)‖ ≤ B) (hty : ‖Ring.inverse (Y+D)‖ ≤ B) :
    ‖wood D X - wood D Y‖ ≤ A^2 * B^2 * ‖X-Y‖ := by
  rw [wood_difference hx hy]
  have h₁ := middle_bound hd hty
  have h₂ : ‖Ring.inverse (X+D)*D‖ ≤ B*A :=
    (norm_mul_le _ _).trans (mul_le_mul htx hd (norm_nonneg _) ((norm_nonneg _).trans htx))
  have h₃ : ‖D*Ring.inverse (Y+D)*(X-Y)‖ ≤ A*B*‖X-Y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  exact (norm_mul_le _ _).trans ((mul_le_mul h₃ h₂ (norm_nonneg _)
    ((norm_nonneg _).trans h₃)).trans_eq (by ring))

end Wood

section Inverse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T W X : E →L[ℂ] E} {m M : ℝ}

/-- Coercivity up to a complex phase controls both surjectivity and the
norm of the inverse on a Hilbert space. -/
theorem inverse_norm (hm : 0 < m) (h : ∀ u, ‖u‖^2 * m ≤ ‖⟪T u, u⟫_ℂ‖) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ m⁻¹ := by
  have hu := T.isUnit_of_forall_le_norm_inner_map (c := ⟨m, hm.le⟩)
    (show (0:ℝ≥0) < ⟨m, hm.le⟩ from hm) h
  refine ⟨hu, (Ring.inverse T).opNorm_le_bound (inv_nonneg.mpr hm.le) fun u => ?_⟩
  let v := Ring.inverse T u
  have hv : T v = u := by
    change (T * Ring.inverse T) u = u
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  change ‖v‖ ≤ _
  by_cases hz : v = 0
  · rw [hz, norm_zero]; positivity
  have he := (h v).trans (norm_inner_le_norm _ _)
  rw [hv] at he
  rw [inv_mul_eq_div, le_div_iff₀ hm]
  apply (mul_le_mul_right (norm_pos_iff.mpr hz)).mp
  linarith only [he]

/-- For W = D₀ − i m I with D₀ self-adjoint, the first inequality below
holds with equality. The sandwiched real kernel X has real diagonal form. -/
theorem inverse_pair (hm : 0 < m) (hM : 0 < M) (hW : ‖W‖ ≤ M)
    (hIm : ∀ u, ‖u‖^2*m ≤ (⟪W u, u⟫_ℂ).im)
    (hX : ∀ u, (⟪X u, u⟫_ℂ).im = 0) :
    IsUnit W ∧ ‖Ring.inverse W‖ ≤ m⁻¹ ∧ IsUnit (X+Ring.inverse W) ∧
    ‖Ring.inverse (X+Ring.inverse W)‖ ≤ M^2/m := by
  obtain ⟨hw, hn⟩ := inverse_norm hm (T := W) fun u =>
    (hIm u).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  refine ⟨hw, hn, ?_⟩
  rw [← inv_div m (M^2)]
  apply inverse_norm (by positivity)
  intro u
  let v := Ring.inverse W u
  have hv : W v = u := by
    change (W*Ring.inverse W) u = u
    rw [Ring.mul_inverse_cancel _ hw]
    rfl
  have hmul := (W.le_opNorm v).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  rw [hv] at hmul
  have he : (⟪(X+Ring.inverse W) u, u⟫_ℂ).im = -(⟪W v, v⟫_ℂ).im := by
    rw [ContinuousLinearMap.add_apply, inner_add_left, Complex.add_im, hX, zero_add]
    change (⟪v,u⟫_ℂ).im = _
    rw [← hv, ← inner_conj_symm, Complex.conj_im]
  have hl : ‖u‖^2*(m/M^2) ≤ ‖v‖^2*m := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hmul 2)
      (by positivity : 0 ≤ m/M^2)).trans_eq ?_
    field_simp
    ring
  exact (hl.trans (hIm v)).trans (by
    have hu := (neg_le_abs (⟪(X+Ring.inverse W) u,u⟫_ℂ).im).trans
      (Complex.abs_im_le_norm _)
    rw [he, neg_neg] at hu
    exact hu)

end Inverse

section Extrapolate
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

def coeff (n j : ℕ) : ℝ := (-1)^j * (n.choose j : ℝ)

/-- The j-th binomial weight for j ≥ 1. -/
def omega (n j : ℕ) : ℝ := -coeff n j

theorem omega_formula {j : ℕ} (hj : 0 < j) (n : ℕ) :
    omega n j = (-1)^(j-1) * (n.choose j : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp [omega, coeff, pow_succ]

def extrapolate (n : ℕ) (Z : ℕ → R) : R :=
  ∑ j ∈ range n, omega n (j+1) • Z (j+1)

def diff (n : ℕ) (Z : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ range (n+1), coeff n j • Z (k+j)

private theorem diff_succ (n : ℕ) (Z : ℕ → R) (k : ℕ) :
    diff (n+1) Z k = diff n Z k - diff n Z (k+1) := by
  have hc (j : ℕ) : coeff (n+1) (j+1) = coeff n (j+1) - coeff n j := by
    simp only [coeff, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
    ring
  have h0 (n : ℕ) : coeff n 0 = 1 := by simp [coeff]
  have h1 : coeff n (n+1) = 0 := by simp [coeff]
  have hi (j : ℕ) : k+1+j = k+(j+1) := by omega
  unfold diff
  rw [sum_range_succ', sum_range_succ' (fun j => coeff n j • Z (k+j))]
  simp_rw [hc, sub_smul, hi]
  rw [sum_sub_distrib, sum_range_succ (fun j => coeff n (j+1) • Z (k+(j+1))),
      h0, h0, h1, zero_smul, add_zero]
  abel

private theorem diff_zero (n : ℕ) (Z : ℕ → R) :
    diff n Z 0 = Z 0 - extrapolate n Z := by
  rw [diff, sum_range_succ', extrapolate]
  simp only [zero_add, omega, neg_smul, sum_neg_distrib, sub_neg_eq_add]
  rw [show coeff n 0 = 1 by simp [coeff], one_smul, add_comm]

/-- Consecutive damped resolvents, separated by the bounded perturbation H. -/
def chain (H : R) (Z : ℕ → R) (k : ℕ) : ℕ → R
  | 0 => Z k
  | n+1 => chain H Z k n * H * Z (k+n+1)

private theorem chain_step {H : R} {Z : ℕ → R} {N : ℕ}
    (hs : ∀ j < N, Z j - Z (j+1) = Z j * H * Z (j+1)) (n k : ℕ)
    (hk : k+n < N) :
    chain H Z k n - chain H Z (k+1) n = ((n:ℝ)+1) • chain H Z k (n+1) := by
  induction n generalizing k with
  | zero => simpa [chain] using hs k (by omega)
  | succ n ih =>
    let P := chain H Z k n
    let Q := chain H Z (k+1) n
    let u := k+n+1
    have hu : u < N := by unfold u; omega
    have hd : P-Q = ((n:ℝ)+1) • (P * H * Z u) := ih k (by omega)
    change P * H * Z u - Q * H * Z (k+1+n+1) =
      _ • (P * H * Z u * H * Z (k+(n+1)+1))
    rw [show k+1+n+1 = u+1 by unfold u; omega, show k+(n+1)+1 = u+1 by unfold u; omega]
    calc
      _ = (P-Q)*H*Z (u+1) + P*H*(Z u - Z (u+1)) := by
        rw [sub_mul, sub_mul, mul_sub]; abel
      _ = _ := by
        rw [hd, smul_mul_assoc, smul_mul_assoc, hs u hu, Nat.cast_succ, add_smul _ (1:ℝ),
          one_smul]
        simp only [mul_assoc, add_smul, one_smul]

theorem resolvent_diff {H : R} {Z : ℕ → R} {N : ℕ}
    (hs : ∀ j < N, Z j - Z (j+1) = Z j * H * Z (j+1)) (n k : ℕ)
    (hk : k+n ≤ N) :
    diff n Z k = (n.factorial : ℝ) • chain H Z k n := by
  induction n generalizing k with
  | zero => simp [diff, coeff, chain]
  | succ n ih =>
    rw [diff_succ, ih k (by omega), ih (k+1) (by omega), ← smul_sub,
      chain_step hs n k (by omega), smul_smul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, mul_comm]

/-- Exact error identity for the binomial interpolation. Only a
resolvent identity between adjacent nodes is needed. -/
theorem extrapolate_error {H : R} {Z : ℕ → R} {n : ℕ}
    (hs : ∀ j < n, Z j - Z (j+1) = Z j * H * Z (j+1)) :
    Z 0 - extrapolate n Z = (n.factorial : ℝ) • chain H Z 0 n := by
  rw [← diff_zero]
  exact resolvent_diff hs n 0 (by omega)

omit [NormedAlgebra ℝ R] in
theorem chain_norm {H : R} {Z : ℕ → R} {M h : ℝ} {N : ℕ}
    (hH : ‖H‖ ≤ h) (hZ : ∀ j ≤ N, ‖Z j‖ ≤ M) (n k : ℕ) (hk : k+n ≤ N) :
    ‖chain H Z k n‖ ≤ M*(h*M)^n := by
  induction n with
  | zero => simpa [chain] using hZ k hk
  | succ n ih =>
    have h₁ := ih (by omega)
    have h₂ := (norm_mul_le (chain H Z k n) H).trans
      (mul_le_mul h₁ hH (norm_nonneg _) ((norm_nonneg _).trans h₁))
    rw [chain]
    refine (norm_mul_le _ _).trans ((mul_le_mul h₂ (hZ (k+n+1) (by omega))
      (norm_nonneg _) ((norm_nonneg _).trans h₂)).trans_eq ?_)
    ring

theorem extrapolate_bound {H : R} {Z : ℕ → R} {n : ℕ} {M h : ℝ}
    (hs : ∀ j < n, Z j - Z (j+1) = Z j * H * Z (j+1))
    (hH : ‖H‖ ≤ h) (hZ : ∀ j ≤ n, ‖Z j‖ ≤ M) :
    ‖extrapolate n Z - Z 0‖ ≤ (n.factorial:ℝ)*M*(h*M)^n := by
  rw [norm_sub_rev, extrapolate_error hs, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (chain_norm hH hZ n 0 (by omega)) (by positivity)

end Extrapolate

section Physical
open FixedMass PAM4D
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

abbrev Operator := UnitTorusOperator
abbrev Hamiltonian := UnitTorusDomain →ₗ[ℂ] UnitTorusL2

variable {A B : Hamiltonian} {R S H W D P : Operator}

/-- Perturbation by H on the common Fourier domain, with the original
resolvent acting on the left. -/
theorem inverse_step (hR : IsDomainInverse A R) (hS : IsDomainInverse B S)
    (hAB : ∀ u, B u = A u + H (u : UnitTorusL2)) :
    R - S = R * H * S := by
  ext x : 1
  have he := hS.apply_inverse x
  rw [hAB] at he
  have hr := congrArg R he
  rw [map_add, hR.inverse_apply] at hr
  change R x - S x = R (H (S x))
  exact sub_eq_iff_eq_add'.mpr hr.symm

/-- This covers both the auxiliary scalar damping and the final
extrapolation of the localized damping. -/
theorem inverse_interpolation {n : ℕ} {Z : ℕ → Operator} {T : ℕ → Hamiltonian}
    {M h : ℝ} (hZ : ∀ j ≤ n, IsDomainInverse (T j) (Z j))
    (hT : ∀ j < n, ∀ u, T (j+1) u = T j u + H (u : UnitTorusL2))
    (hH : ‖H‖ ≤ h) (hb : ∀ j ≤ n, ‖Z j‖ ≤ M) :
    ‖extrapolate n Z - Z 0‖ ≤ (n.factorial:ℝ)*M*(h*M)^n := by
  apply extrapolate_bound _ hH hb
  intro j hj
  exact inverse_step (hZ j hj.le) (hZ (j+1) hj) (hT j hj)

/-- Recover the inverse of the perturbed operator from the real inverse.
P here denotes the two exterior factors P^(1/2) in the manuscript. -/
theorem wood_on_inverse (hR : IsDomainInverse A R) (hS : IsDomainInverse B S)
    (hAB : ∀ u, B u = A u + (P*W*P) (u : UnitTorusL2))
    (hWD : W*D = 1) (hDW : D*W = 1) (hu : IsUnit (P*R*P+D)) :
    wood D (P*R*P) = P*S*P := by
  have he : R-S = S*(P*W*P)*R := by
    have hh := inverse_step (H := -(P*W*P)) hS hR (fun u => by
      rw [hAB, ContinuousLinearMap.neg_apply, add_neg_cancel_right])
    rw [mul_neg, neg_mul] at hh
    simpa only [neg_sub, neg_neg] using congrArg Neg.neg hh
  have hc : P*S*P*(1+W*(P*R*P)) = P*R*P := by
    rw [mul_add, mul_one]
    have eq : P*S*P*(W*(P*R*P)) = P*(R-S)*P := by
      rw [he]
      simp only [mul_assoc]
    rw [eq, mul_sub, sub_mul, add_sub_cancel]
  obtain ⟨hv, hv'⟩ := wood_identity hWD hDW hu
  rw [← hv']
  calc
    _ = P*S*P*(1+W*(P*R*P))*Ring.inverse (1+W*(P*R*P)) := by rw [hc]
    _ = _ := by rw [mul_assoc, Ring.mul_inverse_cancel _ hv, mul_one]

end Physical

section Observable
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W X Y : E →L[ℂ] E} {e : E} {m M : ℝ}

def weightSum (n : ℕ) : ℝ := ∑ j ∈ range n, |omega n (j+1)|

theorem extrapolate_le {n : ℕ} {F : ℕ → ℝ} {a : ℝ}
    (h : ∀ j ∈ range n, |F (j+1)| ≤ a) :
    |extrapolate n F| ≤ weightSum n * a := by
  unfold extrapolate weightSum
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

theorem extrapolate_diff (n : ℕ) (F G : ℕ → ℝ) :
    extrapolate n F - extrapolate n G = extrapolate n (fun j => F j - G j) := by
  simp only [extrapolate, smul_sub, sum_sub_distrib]

def entry (e : E) (T : E →L[ℂ] E) : ℝ := (⟪e, T e⟫_ℂ).re

theorem entry_le (he : ‖e‖ = 1) (T : E →L[ℂ] E) : |entry e T| ≤ ‖T‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [he, one_mul]
  simpa only [he, mul_one] using T.le_opNorm e

theorem entry_diff (e : E) (T V : E →L[ℂ] E) :
    entry e T - entry e V = entry e (T-V) := by
  rw [entry, entry, entry, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]

/-- Real part of B_j for D = W_j⁻¹, expressed using a bounded sandwich. -/
def sample (r : ℝ) (e : E) (D X : E →L[ℂ] E) : ℝ :=
  Real.exp (r^2) * entry e (wood D X)

/-- Formula (readout), with b = βN, K = K_(d,0), and X = P^(1/2)K'P^(1/2). -/
def J (n : ℕ) (b K r : ℝ) (e : E) (D : ℕ → E →L[ℂ] E) (X : E →L[ℂ] E) : ℝ :=
  -(b^(1/4:ℝ)) * (K⁻¹)^2 * (extrapolate n (fun j => sample r e (D j) X) - K)

def gain (b K : ℝ) : ℝ := |-(b^(1/4:ℝ)) * (K⁻¹)^2|

structure GoodNodes (n : ℕ) (D : ℕ → E →L[ℂ] E) (A B : ℝ) (X : E →L[ℂ] E) : Prop where
  bound : ∀ j ∈ range n, ‖D (j+1)‖ ≤ A
  unit : ∀ j ∈ range n, IsUnit (X+D (j+1))
  inverse : ∀ j ∈ range n, ‖Ring.inverse (X+D (j+1))‖ ≤ B

variable {n : ℕ} {D : ℕ → E →L[ℂ] E} {A B : ℝ}

theorem J_bound (b K r : ℝ) (he : ‖e‖ = 1) (h : GoodNodes n D A B X) :
    |J n b K r e D X| ≤ gain b K *
      (weightSum n * (Real.exp (r^2) * (A+A^2*B)) + |K|) := by
  rw [J, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (extrapolate_le ?_) le_rfl)) (abs_nonneg _)
  intro j hj
  rw [sample, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    ((entry_le he _).trans (wood_bound (h.bound j hj) (h.inverse j hj))) (Real.exp_pos _).le

theorem J_lipschitz (b K r : ℝ) (he : ‖e‖ = 1)
    (hx : GoodNodes n D A B X) (hy : GoodNodes n D A B Y) :
    |J n b K r e D X - J n b K r e D Y| ≤
      gain b K * weightSum n * Real.exp (r^2) * A^2 * B^2 * ‖X-Y‖ := by
  rw [J, J, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, extrapolate_diff]
  have h : ∀ j ∈ range n, |sample r e (D (j+1)) X - sample r e (D (j+1)) Y| ≤
      Real.exp (r^2) * (A^2*B^2*‖X-Y‖) := by
    intro j hj
    rw [sample, sample, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), entry_diff]
    refine mul_le_mul_of_nonneg_left ((entry_le he _).trans ?_) (Real.exp_pos _).le
    exact wood_lipschitz (hx.bound j hj) (hx.unit j hj) (hy.unit j hj)
      (hx.inverse j hj) (hy.inverse j hj)
  refine (mul_le_mul_of_nonneg_left (extrapolate_le (n := n) (F := fun j =>
    sample r e (D j) X - sample r e (D j) Y) h) (abs_nonneg _)).trans_eq ?_
  unfold gain
  ring

theorem nodes_of_imaginary [CompleteSpace E] {W : ℕ → E →L[ℂ] E}
    (hm : 0 < m) (hM : 0 < M) (hW : ∀ j ∈ range n, ‖W (j+1)‖ ≤ M)
    (hIm : ∀ j ∈ range n, ∀ u, ‖u‖^2*m ≤ (⟪W (j+1) u, u⟫_ℂ).im)
    (hX : ∀ u, (⟪X u, u⟫_ℂ).im = 0) :
    GoodNodes n (fun j => Ring.inverse (W j)) m⁻¹ (M^2/m) X := by
  have h j hj := inverse_pair hm hM (hW j hj) (hIm j hj) hX
  exact ⟨fun j hj => (h j hj).2.1, fun j hj => (h j hj).2.2.1, fun j hj => (h j hj).2.2.2⟩

end Observable

section OnConstant
open FixedMass PAM4D
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- On a screened inverse, the two heat factors applied to the constant
mode give exp(−r²), cancelling the prefactor in the observable. -/
theorem sample_on_inverse {A B : Hamiltonian} {R S P W D : Operator} {e : UnitTorusL2}
    (r : ℝ) (hR : IsDomainInverse A R) (hS : IsDomainInverse B S)
    (hAB : ∀ u, B u = A u + (P*W*P) (u : UnitTorusL2))
    (hWD : W*D = 1) (hDW : D*W = 1) (hu : IsUnit (P*R*P+D))
    (hP : ∀ v, ⟪e, P v⟫_ℂ = ⟪P e, v⟫_ℂ)
    (he : P e = (Real.exp (-(r^2)/2) : ℂ) • e) :
    sample r e D (P*R*P) = entry e S := by
  rw [sample, wood_on_inverse hR hS hAB hWD hDW hu]
  change Real.exp (r^2) * (⟪e, P (S (P e))⟫_ℂ).re = _
  rw [hP, he, map_smul, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, entry]
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show r^2+ -(r^2)/2+ -(r^2)/2 = 0 by ring, Real.exp_zero, one_mul]

end OnConstant

section TwoDampings

theorem extrapolate_compare {n : ℕ} {F G : ℕ → ℝ} {a : ℝ}
    (h : ∀ j ∈ range n, |F (j+1) - G (j+1)| ≤ a) :
    |extrapolate n F - extrapolate n G| ≤ weightSum n * a := by
  rw [extrapolate_diff]
  exact extrapolate_le h

/-- Two consecutive extrapolations. A and B are the expected matrix
elements at the two endpoints r and d, in d-units. The second index
denotes auxiliary damping. Only strictly positive nodes are compared. -/
theorem double_extrapolation {n : ℕ} {A B : ℕ → ℕ → ℝ} {u v w ε : ℝ}
    (hA : ∀ j ∈ range n, |A (j+1) 0 - extrapolate n (A (j+1))| ≤ u)
    (hB : ∀ j ∈ range n, |B (j+1) 0 - extrapolate n (B (j+1))| ≤ v)
    (hC : ∀ j ∈ range n, ∀ k ∈ range n,
      |A (j+1) (k+1) - B (j+1) (k+1)| ≤ ε)
    (hD : |extrapolate n (fun j => B j 0) - B 0 0| ≤ w) :
    |extrapolate n (fun j => A j 0) - B 0 0| ≤
      weightSum n * (u + weightSum n * ε + v) + w := by
  refine (abs_sub_le _ (extrapolate n (fun j => B j 0)) _).trans
    (add_le_add (extrapolate_compare ?_) hD)
  intro j hj
  have hc := extrapolate_compare (F := A (j+1)) (G := B (j+1)) (hC j hj)
  have hd := hB j hj
  rw [abs_sub_comm] at hd
  refine (abs_sub_le _ (extrapolate n (B (j+1))) _).trans (add_le_add ?_ hd)
  exact (abs_sub_le _ (extrapolate n (A (j+1))) _).trans (add_le_add (hA j hj) hc)

end TwoDampings

section Expectation
open Set
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

theorem split_expectation {F G : Ω → ℝ} {bad : Set Ω} {r c : ℝ}
    (hf : Integrable F μ) (hg : Integrable G μ) (hb : MeasurableSet bad) (hr : 0 ≤ r)
    (hgood : ∀ ω ∉ bad, |F ω-G ω| ≤ r) (hbad : ∀ ω ∈ bad, |F ω-G ω| ≤ c) :
    |(∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ| ≤ r + μ.real bad*c := by
  have hi : Integrable (bad.indicator (fun _ => c)) μ := (integrable_const _).indicator hb
  have hp (ω : Ω) : ‖(F-G) ω‖ ≤ r + bad.indicator (fun _ => c) ω := by
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    by_cases h : ω ∈ bad
    · rw [indicator_of_mem h]
      exact (hbad ω h).trans (le_add_of_nonneg_left hr)
    · rw [indicator_of_not_mem h, add_zero]
      exact hgood ω h
  rw [← integral_sub' hf hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hf.sub hg).norm
    ((integrable_const r).add hi) hp).trans_eq ?_)
  rw [integral_add' (integrable_const r) hi, integral_indicator_const _ hb, smul_eq_mul]
  simp

private theorem expected_sample {X : Ω → E →L[ℂ] E} {e : E}
    {D : ℕ → E →L[ℂ] E} {b K r : ℝ}
    (h : ∀ j ∈ range n, Integrable (fun ω => sample r e (D (j+1)) (X ω)) μ) :
    (∫ ω, J n b K r e D (X ω) ∂μ) =
      -(b^(1/4:ℝ))*(K⁻¹)^2 *
        (extrapolate n (fun j => ∫ ω, sample r e (D j) (X ω) ∂μ) - K) := by
  let F (j : ℕ) (ω : Ω) := omega n (j+1)*sample r e (D (j+1)) (X ω)
  have hi (j : ℕ) (hj : j ∈ range n) : Integrable (F j) μ :=
    (h j hj).const_mul _
  unfold J extrapolate
  simp only [smul_eq_mul]
  rw [integral_const_mul, integral_sub (integrable_finset_sum _ hi) (integrable_const _),
      integral_finset_sum _ hi]
  simp [F, integral_const_mul]

/-- From the two sample comparisons and (mpbound) to (critread). Here
G contains the true damped constant-mode entries and a is the recorded
mean at d. The normalization is applied only after taking expectations. -/
theorem critread {X : Ω → E →L[ℂ] E} {e : E}
    {D : ℕ → E →L[ℂ] E} {b K r a δ c ε : ℝ} {bad : Set Ω}
    {G : ℕ → Ω → ℝ}
    (hf : ∀ j ∈ range n, Integrable (fun ω => sample r e (D (j+1)) (X ω)) μ)
    (hg : ∀ j ∈ range n, Integrable (G (j+1)) μ) (hb : MeasurableSet bad) (hδ : 0 ≤ δ)
    (hgood : ∀ j ∈ range n, ∀ ω ∉ bad, |sample r e (D (j+1)) (X ω) - G (j+1) ω| ≤ δ)
    (hbad : ∀ j ∈ range n, ∀ ω ∈ bad, |sample r e (D (j+1)) (X ω) - G (j+1) ω| ≤ c)
    (hmp : |(K⁻¹)^2 * (extrapolate n (fun j => ∫ ω, G j ω ∂μ) - K) - a| ≤ ε) :
    |(∫ ω, J n b K r e D (X ω) ∂μ) - (-(b^(1/4:ℝ))*a)| ≤
      gain b K * (weightSum n * (δ + μ.real bad*c)) + |-(b^(1/4:ℝ))| * ε := by
  let T (j : ℕ) := ∫ ω, G j ω ∂μ
  let F (j : ℕ) := ∫ ω, sample r e (D j) (X ω) ∂μ
  have hc : |extrapolate n F - extrapolate n T| ≤ weightSum n*(δ+μ.real bad*c) :=
    extrapolate_compare (fun j hj => split_expectation (hf j hj) (hg j hj) hb hδ
      (hgood j hj) (hbad j hj))
  rw [expected_sample hf]
  refine (abs_sub_le _ (-(b^(1/4:ℝ))*(K⁻¹)^2*(extrapolate n T - K)) _).trans
    (add_le_add ?_ ?_)
  · rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  · rw [mul_assoc, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hmp (abs_nonneg _)

end Expectation

end Critical.Readout
