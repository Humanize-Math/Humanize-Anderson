import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PAM4D

open Finset

/-- The finite geometric inverse used for every propagator in §2. -/
def neumann {R : Type*} [Ring R] (N : ℕ) (X : R) : R :=
  ∑ j ∈ range N, X ^ j

/-- The finite unrenormalized vertex with potential `U` and propagator `K`. -/
def finiteVertex {R : Type*} [Ring R] (N : ℕ) (U K : R) : R :=
  neumann N (U * K) * U

section FiniteAlgebra

variable {R S : Type*} [Ring R] [Ring S]

theorem one_sub_mul_neumann {X : R} {N : ℕ} (h : X ^ N = 0) :
    (1 - X) * neumann N X = 1 := by
  rw [neumann, mul_neg_geom_sum, h, sub_zero]

theorem neumann_mul_one_sub {X : R} {N : ℕ} (h : X ^ N = 0) :
    neumann N X * (1 - X) = 1 := by
  rw [neumann, geom_sum_mul_neg, h, sub_zero]

theorem finiteVertex_eq_sum (N : ℕ) (U K : R) :
    finiteVertex N U K = ∑ j ∈ range N, (U * K) ^ j * U := by
  rw [finiteVertex, neumann, sum_mul]

theorem map_finiteVertex (f : R →+* S) (N : ℕ) (U K : R) :
    f (finiteVertex N U K) = finiteVertex N (f U) (f K) := by
  simp [finiteVertex, neumann]

theorem finiteVertex_eq_of_mul_eq {N : ℕ} {U K V : R} (h : (U * K) ^ N = 0)
    (hV : (1 - U * K) * V = U) : finiteVertex N U K = V := by
  unfold finiteVertex
  nth_rw 2 [← hV]
  rw [← mul_assoc, neumann_mul_one_sub h, one_mul]

theorem mul_finiteVertex {N : ℕ} {U K : R} (h : (U * K) ^ N = 0) :
    (1 - U * K) * finiteVertex N U K = U := by
  rw [finiteVertex, ← mul_assoc, one_sub_mul_neumann h, one_mul]

/-- Successive vertex updates compose by addition of the two propagators
    (Lemma `lo:style-quotient`). -/
theorem finiteVertex_comp {N M P : ℕ} {U K H : R}
    (hK : (U * K) ^ N = 0) (hKH : (U * (K + H)) ^ P = 0)
    (hH : (finiteVertex N U K * H) ^ M = 0) :
    finiteVertex M (finiteVertex N U K) H = finiteVertex P U (K + H) := by
  let V := finiteVertex N U K
  let W := finiteVertex M V H
  have hV : (1 - U * K) * V = U := mul_finiteVertex hK
  have hW : (1 - V * H) * W = V := mul_finiteVertex hH
  have hfac : (1 - U * K) * (1 - V * H) = 1 - U * (K + H) := by
    rw [mul_sub, mul_one, ← mul_assoc, hV]
    noncomm_ring
  change W = finiteVertex P U (K + H)
  symm
  apply finiteVertex_eq_of_mul_eq hKH
  rw [← hfac, mul_assoc, hW, hV]

/-- A stronger version of cutoff compatibility, allowing different lengths of
    the two finite inverses once their remainders vanish. -/
theorem map_finiteVertex_of_pow_eq_zero (f : R →+* S) {N M : ℕ} {U K : R}
    (h : (U * K) ^ N = 0) (h' : (f U * f K) ^ M = 0) :
    f (finiteVertex N U K) = finiteVertex M (f U) (f K) := by
  symm
  apply finiteVertex_eq_of_mul_eq h'
  have heq := congrArg f (mul_finiteVertex h)
  simpa only [map_mul, map_sub, map_one] using heq

/-- The exact vertex differential equation `V̇ = V H V` in any finite
    coefficient algebra on which the path derivative is defined. -/
theorem finiteVertex_derivation {N : ℕ} {U K : R} (h : (U * K) ^ N = 0)
    (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (h1 : D 1 = 0) (hU : D U = 0) :
    D (finiteVertex N U K) = finiteVertex N U K * D K * finiteVertex N U K := by
  let V := finiteVertex N U K
  have hV : (1 - U * K) * V = U := mul_finiteVertex h
  have hDifferentiated := congrArg D hV
  rw [hD, map_sub, h1, hD U K, hU, zero_mul, zero_add, zero_sub] at hDifferentiated
  have hDiff : (1 - U * K) * D V = U * D K * V := by
    rw [neg_mul, neg_add_eq_sub, sub_eq_zero] at hDifferentiated
    exact hDifferentiated
  calc
    D V = neumann N (U * K) * ((1 - U * K) * D V) := by
      rw [← mul_assoc, neumann_mul_one_sub h, one_mul]
    _ = V * D K * V := by rw [hDiff, ← mul_assoc, ← mul_assoc]; rfl

/-- The finite resolvent is a two-sided inverse, including for noncommuting
    operator coefficients (Lemma `lo:detail-finite-construction`). -/
theorem finiteResolvent_twoSided {N : ℕ} {A G U : R} (hAG : A * G = 1)
    (hGA : G * A = 1) (h : (U * G) ^ N = 0) :
    let P := G + G * finiteVertex N U G * G
    (A - U) * P = 1 ∧ P * (A - U) = 1 := by
  let L := neumann N (U * G)
  have hL : (1 - U * G) * L = 1 := one_sub_mul_neumann h
  have hR : L * (1 - U * G) = 1 := neumann_mul_one_sub h
  have hP : G + G * finiteVertex N U G * G = G * L := by
    have hl := hR
    rw [mul_sub, mul_one] at hl
    have heq : 1 + L * (U * G) = L := by
      rw [← hl]; noncomm_ring
    rw [← heq]
    change G + G * (L * U) * G = G * (1 + L * (U * G))
    noncomm_ring
  have hA : A - U = (1 - U * G) * A := by
    rw [sub_mul, one_mul, mul_assoc, hGA, mul_one]
  dsimp only
  rw [hP, hA]
  constructor
  · calc
      (1 - U * G) * A * (G * L) = (1 - U * G) * (A * G) * L := by noncomm_ring
      _ = 1 := by rw [hAG, mul_one, hL]
  · calc
      G * L * ((1 - U * G) * A) = G * (L * (1 - U * G)) * A := by noncomm_ring
      _ = 1 := by rw [hR, mul_one, hGA]

end FiniteAlgebra

section Degrees

open Polynomial

variable {R : Type*} [Ring R]

/-- No monomial below degree `d` is present. -/
def VanishesBelow (d : ℕ) (F : R[X]) : Prop := ∀ n < d, F.coeff n = 0

theorem VanishesBelow.mono {a b : ℕ} {F : R[X]} (hF : VanishesBelow b F) (h : a ≤ b) :
    VanishesBelow a F := fun _ hn => hF _ (hn.trans_le h)

theorem VanishesBelow.add {d : ℕ} {F G : R[X]} (hF : VanishesBelow d F)
    (hG : VanishesBelow d G) : VanishesBelow d (F + G) := by
  intro n hn
  simp [hF n hn, hG n hn]

theorem VanishesBelow.mul {a b : ℕ} {F G : R[X]} (hF : VanishesBelow a F)
    (hG : VanishesBelow b G) : VanishesBelow (a + b) (F * G) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hsum := Finset.mem_antidiagonal.mp hij
  by_cases hi : ij.1 < a
  · rw [hF _ hi, zero_mul]
  · rw [hG _ (by omega), mul_zero]

theorem VanishesBelow.pow {a : ℕ} {F : R[X]} (hF : VanishesBelow a F) (j : ℕ) :
    VanishesBelow (j * a) (F ^ j) := by
  induction j with
  | zero => simp [VanishesBelow]
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hF

theorem vertexTerm_vanishesBelow {U K : R[X]} (hU : VanishesBelow 1 U) (j : ℕ) :
    VanishesBelow (j + 1) ((U * K)^j * U) := by
  have hK : VanishesBelow 0 K := by simp [VanishesBelow]
  simpa using ((hU.mul hK).pow j).mul hU

/-- Agreement of the vertex in all retained degrees for two successive
    truncation levels, with no commutativity of operator coefficients. -/
theorem coeff_finiteVertex_cutoff {U K : R[X]} (hU : VanishesBelow 1 U)
    {n M N : ℕ} (hn : n ≤ M) (hMN : M ≤ N) :
    (finiteVertex (M + 1) U K).coeff n = (finiteVertex (N + 1) U K).coeff n := by
  simp_rw [finiteVertex_eq_sum, Polynomial.finset_sum_coeff]
  apply Finset.sum_subset (range_mono (Nat.succ_le_succ hMN))
  intro j hj hSmall
  have hjM : ¬ j < M + 1 := by simpa using hSmall
  exact vertexTerm_vanishesBelow hU j n (by omega)

/-- In a product with at least two potentials, changing a degree-`d`
    counterterm first affects degree `d+1`. -/
theorem vertexTerm_sub_vanishesBelow {U V K : R[X]} (hU : VanishesBelow 1 U)
    (hV : VanishesBelow 1 V) {d : ℕ} (hUV : VanishesBelow d (U - V)) (j : ℕ) :
    VanishesBelow (d + j) ((U * K)^j * U - (V * K)^j * V) := by
  have hK : VanishesBelow 0 K := by simp [VanishesBelow]
  induction j with
  | zero => simpa using hUV
  | succ j ih =>
    have hid : (U * K) ^ (j + 1) * U - (V * K) ^ (j + 1) * V =
          (U * K) * ((U * K)^j * U - (V * K)^j * V) +
            ((U - V) * K) * ((V * K)^j * V) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hid]
    apply VanishesBelow.add
    · have h := (hU.mul hK).mul ih
      simpa [Nat.add_comm (1 : ℕ), Nat.add_assoc] using h
    · simpa [Nat.add_assoc] using (hUV.mul hK).mul (vertexTerm_vanishesBelow hV j)

/-- The linear term accounts for the complete effect of changing a
    degree-`d` counterterm on the terminal mass in degrees through `d`. -/
theorem coeff_finiteVertex_sub_eq_coeff_sub {U V K : R[X]} {d n N : ℕ}
    (hU : VanishesBelow 1 U) (hV : VanishesBelow 1 V)
    (hUV : VanishesBelow d (U - V)) (hn : n ≤ d) :
    (finiteVertex (N + 1) U K).coeff n - (finiteVertex (N + 1) V K).coeff n =
      (U - V).coeff n := by
  simp_rw [finiteVertex_eq_sum, Polynomial.finset_sum_coeff]
  rw [← sum_sub_distrib, sum_range_succ']
  have hz : (∑ j ∈ range N,
      (((U * K) ^ (j + 1) * U).coeff n - ((V * K) ^ (j + 1) * V).coeff n)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp only [← coeff_sub]
    exact vertexTerm_sub_vanishesBelow hU hV hUV (j + 1) n (by omega)
  rw [hz, zero_add]
  simp

variable {A : Type*} [AddCommGroup A]

/-- Triangular construction of the potential, with a degreewise mass map
    and scalar identity embedding. `N` is the fixed geometric cutoff. -/
noncomputable def normalizedPotential (M : R →+ A) (J : A →+ R) (N : ℕ) (K W : R[X]) : ℕ → R[X]
  | 0 => W
  | d + 1 =>
      let U := normalizedPotential M J N K W d
      U - monomial (d + 1) (J (M ((finiteVertex (N + 1) U K).coeff (d + 1))))

/-- The recursion annihilates each positive-degree terminal mass by the
    time its degree is reached. -/
theorem normalizedPotential_normalization (M : R →+ A) (J : A →+ R)
    (hMJ : ∀ c, M (J c) = c) (N : ℕ) (K W : R[X]) (hW : VanishesBelow 1 W) :
    ∀ q : ℕ,
      VanishesBelow 1 (normalizedPotential M J N K W q) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ q →
        M ((finiteVertex (N + 1) (normalizedPotential M J N K W q) K).coeff n) = 0 := by
  intro q
  induction q with
  | zero => exact ⟨hW, fun _ hn hq => by omega⟩
  | succ q ih =>
    let U := normalizedPotential M J N K W q
    let correction := J (M ((finiteVertex (N + 1) U K).coeff (q + 1)))
    let V := U - monomial (q + 1) correction
    change VanishesBelow 1 V ∧ _
    have hV : VanishesBelow 1 V := by
      intro n hn
      have hne : q + 1 ≠ n := by omega
      have hu : U.coeff n = 0 := ih.1 n hn
      simp [V, hu, coeff_monomial_of_ne correction hne]
    have hVU : VanishesBelow (q + 1) (V - U) := by
      intro n hn
      have hne : q + 1 ≠ n := by omega
      simp [V, coeff_monomial_of_ne correction hne]
    refine ⟨hV, fun n hn hq => ?_⟩
    change M ((finiteVertex (N + 1) V K).coeff n) = 0
    have h : M ((finiteVertex (N + 1) V K).coeff n) -
        M ((finiteVertex (N + 1) U K).coeff n) = M (V.coeff n) - M (U.coeff n) := by
      simpa only [map_sub, coeff_sub] using
        congrArg M (coeff_finiteVertex_sub_eq_coeff_sub (K := K) (N := N) hV ih.1 hVU hq)
    have hNew : M ((finiteVertex (N + 1) V K).coeff n) =
        M (V.coeff n) - M (U.coeff n) + M ((finiteVertex (N + 1) U K).coeff n) := by
      rw [← h, sub_add_cancel]
    rw [hNew]
    by_cases hEq : n = q + 1
    · subst n
      simp only [show V.coeff (q + 1) = U.coeff (q + 1) - correction by simp [V],
        map_sub, correction, hMJ]
      abel
    · have hnq : n ≤ q := by omega
      have hPrevious : M ((finiteVertex (N + 1) U K).coeff n) = 0 := ih.2 n hn hnq
      have hn' : q + 1 ≠ n := Ne.symm hEq
      rw [show V.coeff n = U.coeff n by simp [V, coeff_monomial_of_ne correction hn'], hPrevious,
        sub_self, zero_add]

/-- Any two normalized potentials whose coefficient differences lie in the
    scalar identity channel agree through the retained degree. -/
theorem normalizedPotential_unique (M : R →+ A) (J : A →+ R)
    (hMJ : ∀ c, M (J c) = c) {U V K : R[X]} {N : ℕ}
    (hU : VanishesBelow 1 U) (hV : VanishesBelow 1 V)
    (hScalar : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∃ c, U.coeff n - V.coeff n = J c)
    (hMassU : ∀ n : ℕ, 1 ≤ n → n ≤ N → M ((finiteVertex (N + 1) U K).coeff n) = 0)
    (hMassV : ∀ n : ℕ, 1 ≤ n → n ≤ N → M ((finiteVertex (N + 1) V K).coeff n) = 0) :
    ∀ n ≤ N, U.coeff n = V.coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn' : 1 ≤ n
    · have hUV : VanishesBelow n (U - V) := by
        intro i hi
        simp [ih i hi (hi.le.trans hn)]
      have h := coeff_finiteVertex_sub_eq_coeff_sub (K := K) (N := N) hU hV hUV le_rfl
      have hMass := congrArg M h
      obtain ⟨c, hc⟩ := hScalar n hn' hn
      rw [map_sub, hMassU n hn' hn, hMassV n hn' hn, sub_self, coeff_sub, hc, hMJ] at hMass
      exact sub_eq_zero.mp (by rw [hc, ← hMass, map_zero])
    · rw [hU _ (by omega), hV _ (by omega)]

/-- Every modification made by the normalization lies in the identity
    channel of the potential. -/
theorem normalizedPotential_scalar (M : R →+ A) (J : A →+ R) (N : ℕ) (K W : R[X])
    (q n : ℕ) : ∃ c, (normalizedPotential M J N K W q).coeff n - W.coeff n = J c := by
  induction q with
  | zero => exact ⟨0, by simp [normalizedPotential]⟩
  | succ q ih =>
    let U := normalizedPotential M J N K W q
    let correction := M ((finiteVertex (N + 1) U K).coeff (q + 1))
    obtain ⟨c, hc⟩ := ih
    change (U.coeff n - W.coeff n) = J c at hc
    change ∃ c, (U - monomial (q + 1) (J correction)).coeff n - W.coeff n = J c
    by_cases hn : q + 1 = n
    · refine ⟨c - correction, ?_⟩
      simp only [coeff_sub, coeff_monomial, hn, if_true, map_sub, ← hc]
      abel
    · exact ⟨c, by simp [coeff_monomial_of_ne _ hn, hc]⟩

/-- The coefficients of the recursively chosen counterterm are independent
    of the geometric cutoff above their degree. -/
theorem normalizedPotential_cutoff (M : R →+ A) (J : A →+ R)
    (hMJ : ∀ c, M (J c) = c) {K W : R[X]} (hW : VanishesBelow 1 W)
    {N N' : ℕ} (hN : N ≤ N') :
    ∀ n ≤ N, (normalizedPotential M J N K W N).coeff n =
      (normalizedPotential M J N' K W N').coeff n := by
  let U := normalizedPotential M J N K W N
  let V := normalizedPotential M J N' K W N'
  have hU := normalizedPotential_normalization M J hMJ N K W hW N
  have hV := normalizedPotential_normalization M J hMJ N' K W hW N'
  refine normalizedPotential_unique M J hMJ (K := K) (N := N) hU.1 hV.1 ?_ hU.2 ?_
  · intro n _ _
    obtain ⟨c, hc⟩ := normalizedPotential_scalar M J N K W N n
    obtain ⟨c', hc'⟩ := normalizedPotential_scalar M J N' K W N' n
    change U.coeff n - W.coeff n = J c at hc
    change V.coeff n - W.coeff n = J c' at hc'
    refine ⟨c - c', ?_⟩
    change U.coeff n - V.coeff n = _
    rw [map_sub, ← hc, ← hc']
    abel
  · intro n hn hcut
    rw [coeff_finiteVertex_cutoff hV.1 hcut hN]
    exact hV.2 n hn (hcut.trans hN)

end Degrees

section LowCumulants

variable {R A : Type*} [CommRing R] [CommRing A]

/-- Second cumulant for a coefficientwise expectation. -/
def secondCumulant (E : R →+ A) (X Y : R) : A := E (X * Y) - E X * E Y

/-- Third cumulant with the moment–cumulant normalization of §2. -/
def thirdCumulant (E : R →+ A) (X Y Z : R) : A :=
  E (X * Y * Z) - E (X * Y) * E Z - E (X * Z) * E Y - E (Y * Z) * E X +
    2 * E X * E Y * E Z

/-- Cumulant product rule when the split slot is the only slot. -/
theorem firstCumulant_product (E : R →+ A) (X Y : R) :
    E (X * Y) = secondCumulant E X Y + E X * E Y := by
  rw [secondCumulant, sub_add_cancel]

/-- Cumulant product rule when there is one other slot. These are the
    third-cumulant and singleton terms in the covariance equation. -/
theorem secondCumulant_product (E : R →+ A) (X Y Z : R) :
    secondCumulant E (X * Y) Z =
      thirdCumulant E X Y Z + E X * secondCumulant E Y Z + secondCumulant E X Z * E Y := by
  unfold secondCumulant thirdCumulant
  ring

end LowCumulants

section CumulantSplitting

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Sum over assignments of the slots in `S` to two ordered blocks. -/
def subsetConvolution (f g : Finset ι → R) (S : Finset ι) : R :=
  ∑ A ∈ S.powerset, f A * g (S \ A)

/-- The two ways of exposing three ordered blocks enumerate the same terms.
    The bijection sends `(U,A)` to `(A,U\A)` for `A ⊆ U ⊆ S`. -/
theorem subsetConvolution_assoc (f g h : Finset ι → R) :
    subsetConvolution (subsetConvolution f g) h = subsetConvolution f (subsetConvolution g h) := by
  funext S
  simp_rw [subsetConvolution, sum_mul, mul_sum, sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩)
    (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, sdiff_subset_sdiff hp.1 (Subset.refl _)⟩
  · rintro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_powerset] at hp ⊢
    exact ⟨union_subset hp.1 (hp.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨U, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    change (⟨A ∪ (U \ A), A⟩ : Sigma (fun _ : Finset ι => Finset ι)) = ⟨U, A⟩
    rw [union_sdiff_of_subset hp.2]
  · rintro ⟨A, B⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    change (⟨A, (A ∪ B) \ A⟩ : Sigma (fun _ : Finset ι => Finset ι)) = ⟨A, B⟩
    rw [union_sdiff_cancel_left (subset_sdiff.mp hp.2).2.symm]
  · rintro ⟨U, A⟩ hp
    simp only [mem_sigma, mem_powerset] at hp
    change (f A * g (U \ A)) * h (S \ U) = f A * (g (U \ A) * h ((S \ A) \ (U \ A)))
    have hRem : (S \ A) \ (U \ A) = S \ U := by
      ext i
      simp only [mem_sdiff]
      by_cases hA : i ∈ A
      · simp [hA, hp.2 hA]
      · simp [hA]
    rw [hRem, mul_assoc]

theorem subsetConvolution_add (f g h : Finset ι → R) :
    subsetConvolution (f + g) h = subsetConvolution f h + subsetConvolution g h := by
  funext S
  simp [subsetConvolution, add_mul, sum_add_distrib]

/-- The distinguished cumulant block is uniquely recoverable from its
    moment expansion because the empty complementary moment is one. -/
theorem subsetConvolution_cancel_right {m f g : Finset ι → R} (hm : m ∅ = 1)
    (h : subsetConvolution f m = subsetConvolution g m) : f = g := by
  funext S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hS := congrFun h S
    have hMem : S ∈ S.powerset := mem_powerset.mpr (Subset.refl _)
    have hSmall : (∑ A ∈ S.powerset.erase S, f A * m (S \ A)) =
        ∑ A ∈ S.powerset.erase S, g A * m (S \ A) := by
      apply Finset.sum_congr rfl
      intro A hA
      obtain ⟨hNe, hSub⟩ := mem_erase.mp hA
      rw [ih A (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hSub, hNe⟩)]
    unfold subsetConvolution at hS
    have hEmpty : m (⊥ : Finset ι) = 1 := hm
    rw [← sum_erase_add _ _ hMem, ← sum_erase_add _ _ hMem, hSmall, sdiff_self, hEmpty,
      mul_one, mul_one] at hS
    exact add_left_cancel hS

/-- The general product law underlying `lo:detail-product-cumulant`,
    derived from the moment expansions by the blocks containing the
    distinguished variables. `sameBlock` is the cumulant with `X` and `Y`
    still in separate argument slots. The hypothesis on `bothMoments`
    enumerates the cases of one common block or two distinct blocks. -/
theorem cumulant_product_from_block_expansions
    {moments yMoments bothMoments merged sameBlock x y : Finset ι → R}
    (hEmpty : moments ∅ = 1)
    (hY : yMoments = subsetConvolution y moments)
    (hMerged : bothMoments = subsetConvolution merged moments)
    (hBoth : bothMoments = subsetConvolution sameBlock moments + subsetConvolution x yMoments) :
    ∀ S, merged S = sameBlock S + ∑ A ∈ S.powerset, x A * y (S \ A) := by
  have h : merged = sameBlock + subsetConvolution x y := by
    apply subsetConvolution_cancel_right hEmpty
    rw [subsetConvolution_add, subsetConvolution_assoc, ← hY]
    exact hMerged.symm.trans hBoth
  exact congrFun h

end CumulantSplitting

/-- A connected Wick graph on `k` slots must have at least `k-1` edges.
    Under that edge bound, every monomial retained at cutoff `M` has
    degree at least `2*k-2`. -/
theorem connectedWick_minDegree {k edges degree : ℕ}
    (hEdges : k - 1 ≤ edges) (hInsertions : 2 * edges ≤ degree) :
    2 * k - 2 ≤ degree := by omega

/-- The order just above the highest retained cumulant has no monomials. -/
theorem wick_upperBoundary {Q edges degree : ℕ} (hCutoff : degree ≤ 2 * Q + 1)
    (hEdges : Q + 1 ≤ edges) (hInsertions : 2 * edges ≤ degree) : False := by omega

/-- Counting the split slot and the prescribed left block gives precisely
    the binomial factor in the hierarchy source. -/
theorem cumulant_split_count (k a : ℕ) :
    (∑ i : Fin k, (((univ : Finset (Fin k)).erase i).powersetCard (a - 1)).card) =
      k * (k - 1).choose (a - 1) := by
  simp [Finset.card_powersetCard, Finset.card_erase_of_mem]

/-- The split multiplicity cancels the three factorial weights in the
    factorial part of `lo:binary-count`. -/
theorem split_factorial (a b k : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : a + b = k + 1) :
    k * (k - 1).choose (a - 1) * a.factorial * b.factorial =
      a * b * k.factorial := by
  have hkpos : 1 ≤ k := by omega
  have hBinom : (k - 1).choose (a - 1) * (a - 1).factorial * (b - 1).factorial =
      (k - 1).factorial := by
    have hs : b - 1 + (a - 1) = k - 1 := by omega
    have h := Nat.add_choose_mul_factorial_mul_factorial (b - 1) (a - 1)
    rw [hs] at h
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hfac (n : ℕ) (hn : 1 ≤ n) : n.factorial = n * (n - 1).factorial := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.factorial_succ, Nat.succ_sub_one]
  calc
    _ = a * b * k * ((k - 1).choose (a - 1) * (a - 1).factorial * (b - 1).factorial) := by
      nth_rw 1 [hfac a ha, hfac b hb]
      ring
    _ = a * b * k.factorial := by rw [hBinom, hfac k hkpos, mul_assoc]

/-- The factorial denominator used to control binary splits. -/
noncomputable def wilsonWeight (ν : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) / ((k : ℝ) + 1) ^ ν

/-- Exact cancellation in the normalized source estimate. -/
theorem split_wilsonWeight (ν : ℝ) (a b k : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : a + b = k + 1) :
    (k : ℝ) * ((k - 1).choose (a - 1) : ℝ) * (wilsonWeight ν a * wilsonWeight ν b) =
      (a : ℝ) * (b : ℝ) * (((k : ℝ) + 1) / (((a : ℝ) + 1) * ((b : ℝ) + 1))) ^ ν *
        wilsonWeight ν k := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (split_factorial a b k ha hb hk)
  push_cast at h
  unfold wilsonWeight
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ = ((k : ℝ) * ((k - 1).choose (a - 1) : ℝ) * (a.factorial : ℝ) *
          (b.factorial : ℝ)) / (((a : ℝ) + 1) ^ ν * ((b : ℝ) + 1) ^ ν) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [h]
      field_simp [show ((k : ℝ) + 1) ^ ν ≠ 0 by positivity]
      ring

/-- Half of the symmetric binary split sum has a summable majorant. -/
theorem split_wilson_majorant {ν : ℝ} (hν : 0 ≤ ν) {a b k : ℕ}
    (hab : a ≤ b) (hk : a + b = k + 1) :
    (a : ℝ) * (b : ℝ) * (((k : ℝ) + 1) / (((a : ℝ) + 1) * ((b : ℝ) + 1))) ^ ν ≤
      2 ^ ν * ((k : ℝ) + 1) * ((a : ℝ) / ((a : ℝ) + 1) ^ ν) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hk' : (a : ℝ) + b = (k : ℝ) + 1 := by exact_mod_cast hk
  have hbase : ((k : ℝ) + 1) / (((a : ℝ) + 1) * ((b : ℝ) + 1)) ≤ 2 / ((a : ℝ) + 1) := by
    rw [div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) hbase hν
  rw [show (2 / ((a : ℝ) + 1)) ^ ν = 2 ^ ν / ((a : ℝ) + 1) ^ ν from
    Real.div_rpow (by positivity) (by positivity) ν] at hpow
  calc
    _ ≤ (a : ℝ) * b * (2 ^ ν / ((a : ℝ) + 1) ^ ν) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (a : ℝ) * ((k : ℝ) + 1) * (2 ^ ν / ((a : ℝ) + 1) ^ ν) := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) a]
    _ = _ := by ring

/-- The majorizing split sum has finite total mass uniformly in the
    cumulant order precisely in the range used by the paper. -/
theorem summable_wilson_majorant {ν : ℝ} (hν : 2 < ν) :
    Summable (fun a : ℕ => (a : ℝ) / ((a : ℝ) + 1) ^ ν) := by
  have hν' : 1 - ν < -1 := by linarith
  have hp := Real.summable_nat_rpow.mpr hν'
  have hs : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (1 - ν)) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff 1).2 hp
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
  intro a
  rw [Real.rpow_sub (by positivity), Real.rpow_one]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- A bound for the complete binary sum in `lo:detail-normalized-source`.
    Each projection of the set of valid splits is injective, so passing to
    the one-variable summable majorant costs only the two half sums. -/
theorem wilson_split_sum {ν : ℝ} (hν : 2 < ν) {k : ℕ} (splits : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ splits, p.1 + p.2 = k + 1) :
    (∑ p ∈ splits, (p.1 : ℝ) * (p.2 : ℝ) *
      (((k : ℝ) + 1) / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ ν) ≤
      2 ^ ν * ((k : ℝ) + 1) *
        (2 * ∑' a : ℕ, (a : ℝ) / ((a : ℝ) + 1) ^ ν) := by
  let f : ℕ → ℝ := fun a => (a : ℝ) / ((a : ℝ) + 1) ^ ν
  let C := (2 : ℝ) ^ ν * ((k : ℝ) + 1)
  have f_nonneg (a : ℕ) : 0 ≤ f a := by dsimp [f]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h₁ : Set.InjOn Prod.fst (↑splits : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    have hP := hs p hp
    have hQ := hs q hq
    exact Prod.ext h (by omega)
  have h₂ : Set.InjOn Prod.snd (↑splits : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    have hP := hs p hp
    have hQ := hs q hq
    exact Prod.ext (by omega) h
  have hf : Summable f := summable_wilson_majorant hν
  have hFirst : (∑ p ∈ splits, f p.1) ≤ ∑' a, f a := by
    rw [← Finset.sum_image h₁]
    exact hf.sum_le_tsum _ (fun i _ => f_nonneg i)
  have hSecond : (∑ p ∈ splits, f p.2) ≤ ∑' a, f a := by
    rw [← Finset.sum_image h₂]
    exact hf.sum_le_tsum _ (fun i _ => f_nonneg i)
  calc
    _ ≤ ∑ p ∈ splits, C * (f p.1 + f p.2) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases h : p.1 ≤ p.2
      · exact (split_wilson_majorant (by linarith) h (hs p hp)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (f_nonneg _)) hC)
      · have h' : p.2 ≤ p.1 := by omega
        have hSum : p.2 + p.1 = k + 1 := by rw [add_comm, hs p hp]
        have hBound := split_wilson_majorant (by linarith : 0 ≤ ν) h' hSum
        have hBound' : (p.1 : ℝ) * (p.2 : ℝ) *
            (((k : ℝ) + 1) / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ ν ≤ C * f p.2 := by
          simpa only [C, f, mul_comm (p.2 : ℝ) (p.1 : ℝ),
            mul_comm ((p.2 : ℝ) + 1) ((p.1 : ℝ) + 1)] using hBound
        exact hBound'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (f_nonneg _)) hC)
    _ = C * ((∑ p ∈ splits, f p.1) + ∑ p ∈ splits, f p.2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((add_le_add hFirst hSecond).trans (by rw [two_mul])) hC

/-- Strict improvement closes any continuous bootstrap on the coupling
    homotopy, including the three bounds of `lo:three-bootstrap`. -/
theorem continuous_bootstrap {B : ℝ → ℝ} (hB : ContinuousOn B (Set.Icc 0 1))
    (h0 : B 0 < 1)
    (hImprove : ∀ v ∈ Set.Icc (0 : ℝ) 1, B v ≤ 1 → B v < 1) :
    ∀ v ∈ Set.Icc (0 : ℝ) 1, B v < 1 := by
  intro v hv
  by_contra! hBad
  have hc : ContinuousOn B (Set.Icc 0 v) :=
    hB.mono (fun _ hx => ⟨hx.1, hx.2.trans hv.2⟩)
  have himage := intermediate_value_Icc hv.1 hc ⟨h0.le, hBad⟩
  obtain ⟨w, hw, hEq⟩ := himage
  exact (hImprove w ⟨hw.1, hw.2.trans hv.2⟩ hEq.le).ne hEq

/-- Strict improvement of the mean, covariance and bare-counterterm
    estimates closes all three bounds in `lo:three-bootstrap`. The arguments
    `X₁`, `X₂`, `Q` are their respective global-in-time quantities divided
    by the fixed target `h`. -/
theorem threeChannel_bootstrap {X₁ X₂ Q : ℝ → ℝ} {A₁ A₂ A₀ : ℝ}
    (hX₁ : ContinuousOn X₁ (Set.Icc 0 1)) (hX₂ : ContinuousOn X₂ (Set.Icc 0 1))
    (hQ : ContinuousOn Q (Set.Icc 0 1))
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₀ : 0 < A₀)
    (hZero₁ : X₁ 0 = 0) (hZero₂ : X₂ 0 = 0) (hZeroQ : Q 0 = 0)
    (hImprove : ∀ v ∈ Set.Icc (0 : ℝ) 1, X₁ v ≤ A₁ → X₂ v ≤ A₂ → Q v ≤ A₀ →
      X₁ v < A₁ ∧ X₂ v < A₂ ∧ Q v < A₀) :
    ∀ v ∈ Set.Icc (0 : ℝ) 1, X₁ v < A₁ ∧ X₂ v < A₂ ∧ Q v < A₀ := by
  let B : ℝ → ℝ := fun v => max (X₁ v / A₁) (max (X₂ v / A₂) (Q v / A₀))
  have hB : ContinuousOn B (Set.Icc 0 1) :=
    (hX₁.div_const A₁).sup ((hX₂.div_const A₂).sup (hQ.div_const A₀))
  have hB₀ : B 0 < 1 := by simp [B, hZero₁, hZero₂, hZeroQ]
  have hStrict (v : ℝ) : B v < 1 ↔ X₁ v < A₁ ∧ X₂ v < A₂ ∧ Q v < A₀ := by
    simp only [B, max_lt_iff, div_lt_iff₀ hA₁, div_lt_iff₀ hA₂, div_lt_iff₀ hA₀, one_mul]
  have hWeak (v : ℝ) : B v ≤ 1 ↔ X₁ v ≤ A₁ ∧ X₂ v ≤ A₂ ∧ Q v ≤ A₀ := by
    simp only [B, max_le_iff, div_le_iff₀ hA₁, div_le_iff₀ hA₂, div_le_iff₀ hA₀, one_mul]
  have hBImprove (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hle : B v ≤ 1) : B v < 1 := by
    obtain ⟨h₁, h₂, h₀⟩ := (hWeak v).mp hle
    exact (hStrict v).mpr (hImprove v hv h₁ h₂ h₀)
  exact fun v hv => (hStrict v).mp (continuous_bootstrap hB hB₀ hBImprove v hv)

/-- A simultaneous choice of the three bootstrap thresholds in §2. The
    constants are fixed by the order of dependence of the paper, and one
    positive tolerance is sufficient for `h` and `T*h`. -/
theorem low_channel_thresholds (D₀ C₀ C₁ C₂ C₃ C₄ : ℝ)
    (hD₀ : 0 ≤ D₀) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (S : ℝ → ℝ → ℝ) (hS : ∀ a b, 0 ≤ S a b) :
    ∃ A₁ A₂ A₀ η : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₀ ∧ 0 < η ∧
      ∀ h Th : ℝ, h ≤ η → Th ≤ η →
        C₀ * D₀ + C₁ * S A₁ A₂ * Th < A₂ ∧
        C₂ * (D₀ + A₂) + C₃ * (A₁ ^ 2 * h + (S A₁ A₂ + A₁ ^ 2) * Th) < A₁ ∧
        D₀ + C₄ * (A₂ + A₁ ^ 2 * h) < A₀ := by
  let A₂ := 4 * (1 + C₀ * D₀)
  let A₁ := 4 * (1 + C₂ * (D₀ + A₂))
  let A₀ := 4 * (1 + D₀ + C₄ * A₂)
  let B₂ := C₁ * S A₁ A₂
  let B₁ := C₃ * (A₁ ^ 2 + (S A₁ A₂ + A₁ ^ 2))
  let B₀ := C₄ * A₁ ^ 2
  let D := 1 + B₁ + B₂ + B₀
  have hA₂ : 0 < A₂ := by dsimp [A₂]; positivity
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hs : 0 ≤ S A₁ A₂ := hS _ _
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨A₁, A₂, A₀, 1 / D, hA₁, hA₂, hA₀, by positivity, ?_⟩
  intro h Th hh hTh
  have hTol (B : ℝ) (hB : B ≤ D) : B * (1 / D) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ hD, one_mul]
    exact hB
  have e₂ := (mul_le_mul_of_nonneg_left hTh hB₂).trans (hTol B₂ (by dsimp [D]; linarith))
  have e₀ := (mul_le_mul_of_nonneg_left hh hB₀).trans (hTol B₀ (by dsimp [D]; linarith))
  have p := mul_le_mul_of_nonneg_left hh (sq_nonneg A₁)
  have q := mul_le_mul_of_nonneg_left hTh (add_nonneg hs (sq_nonneg A₁))
  have e₁ : C₃ * (A₁ ^ 2 * h + (S A₁ A₂ + A₁ ^ 2) * Th) ≤ 1 := by
    calc
      _ ≤ C₃ * (A₁ ^ 2 * (1 / D) + (S A₁ A₂ + A₁ ^ 2) * (1 / D)) :=
        mul_le_mul_of_nonneg_left (add_le_add p q) hC₃
      _ = B₁ * (1 / D) := by dsimp [B₁]; ring
      _ ≤ 1 := hTol B₁ (by dsimp [D]; linarith)
  have hBase₂ : 0 ≤ C₀ * D₀ := mul_nonneg hC₀ hD₀
  have hBase₁ : 0 ≤ C₂ * (D₀ + A₂) := mul_nonneg hC₂ (add_nonneg hD₀ hA₂.le)
  have hBase₀ : 0 ≤ D₀ + C₄ * A₂ := add_nonneg hD₀ (mul_nonneg hC₄ hA₂.le)
  refine ⟨?_, ?_, ?_⟩
  · change B₂ * Th ≤ 1 at e₂
    dsimp [A₂] at ⊢
    exact (add_le_add_left e₂ _).trans_lt (by linarith)
  · change C₂ * (D₀ + A₂) + _ < 4 * (1 + C₂ * (D₀ + A₂))
    linarith
  · change D₀ + C₄ * (A₂ + A₁ ^ 2 * h) < 4 * (1 + D₀ + C₄ * A₂)
    calc
      _ = (D₀ + C₄ * A₂) + (C₄ * A₁ ^ 2) * h := by ring
      _ < _ := by
        change (C₄ * A₁ ^ 2) * h ≤ 1 at e₀
        linarith only [e₀, hBase₀]

open Set MeasureTheory

/-- The sign and the terminal condition in the backwards local mean equation
    `lo:backward-mean` determine its convolution formula. -/
theorem backward_mean_solution {a f : ℝ → ℝ} {t T : ℝ}
    (hDeriv : ∀ u ∈ uIcc t T, HasDerivAt a (2 * a u + f u) u)
    (hTerminal : a T = 0) (hF : ContinuousOn f (uIcc t T)) :
    a t = -(∫ u in t..T, Real.exp (-2 * (u - t)) * f u) := by
  have hDeriv' (u : ℝ) (hu : u ∈ uIcc t T) :
      HasDerivAt (fun v => Real.exp (-2 * (v - t)) * a v)
        (Real.exp (-2 * (u - t)) * f u) u := by
    have hExp := (((hasDerivAt_id u).sub_const t).const_mul (-2)).exp
    convert hExp.mul (hDeriv u hu) using 1
    simp only [id_eq]
    ring
  have hContinuous : ContinuousOn (fun u => Real.exp (-2 * (u - t)) * f u) (uIcc t T) :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-2 * (u - t)))).continuousOn.mul hF
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv' hContinuous.intervalIntegrable
  simp [hTerminal] at h
  simpa only [neg_mul, neg_neg] using congrArg (fun x : ℝ => -x) h.symm

/-- The integrated exponential decay is bounded independently of the
    interval length. -/
theorem exponential_kernel_mass {c t T : ℝ} (hc : 0 < c) :
    (∫ u in t..T, Real.exp (-c * (u - t))) ≤ 1 / c := by
  have hPrimitive (u : ℝ) (_ : u ∈ uIcc t T) :
      HasDerivAt (fun v => -(1 / c) * Real.exp (-c * (v - t)))
        (Real.exp (-c * (u - t))) u := by
    have hExp := (((hasDerivAt_id u).sub_const t).const_mul (-c)).exp
    convert hExp.const_mul (-(1 / c)) using 1
    simp only [id_eq]
    field_simp [hc.ne']
  have hContinuous : Continuous (fun u : ℝ => Real.exp (-c * (u - t))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hPrimitive
    (hContinuous.intervalIntegrable t T)
  rw [h]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hNonneg : 0 ≤ (1 / c) * Real.exp (-c * (T - t)) := by positivity
  linarith

/-- Backward propagation of the local mean has bounded mass uniformly in the
    time interval, which prevents a factor of length `T` in its estimate. -/
theorem backward_mean_kernel_mass {t T : ℝ} :
    (∫ u in t..T, Real.exp (-2 * (u - t))) ≤ 1 / 2 :=
  exponential_kernel_mass (c := 2) (by norm_num)

/-- The arity-dependent factor of `lo:single-transfer`, without its fixed
    spatial prefactor `C_P`. -/
noncomputable def arityKernel (P : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  Real.exp (-(2 * (k : ℝ) - 4) * v) *
    (1 + Real.sqrt ((1 - Real.exp (-2 * v)) * Real.log (2 * (k : ℝ) + 1))) ^ P

/-- Uniform exponential majorant on the scale `k * v`. This gives the
    arity gain without iterating the smoothing constant over time. -/
theorem arityKernel_majorant {P : ℝ} (hP : 0 ≤ P) {k : ℕ} (hk : 3 ≤ k)
    {v : ℝ} (hv : 0 ≤ v) : arityKernel P k v ≤
      Real.exp (3 * P ^ 2) * Real.exp (-((k : ℝ) - 2) * v) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  let z := (2 * (k : ℝ) - 4) * v
  have hz : 0 ≤ z := mul_nonneg (by linarith) hv
  let w := Real.sqrt (6 * z)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw' : w ^ 2 = 6 * z := Real.sq_sqrt (by positivity)
  have hlog : Real.log (2 * (k : ℝ) + 1) ≤ 3 * (2 * (k : ℝ) - 4) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * (k : ℝ) + 1 by linarith)]
  have hroot : Real.sqrt ((1 - Real.exp (-2 * v)) * Real.log (2 * (k : ℝ) + 1)) ≤ w := by
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (2 * v) * Real.log (2 * (k : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
        linarith [Real.add_one_le_exp (-2 * v)]
      _ ≤ (2 * v) * (3 * (2 * (k : ℝ) - 4)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 6 * z := by dsimp [z]; ring
  have hpoly : (1 + Real.sqrt ((1 - Real.exp (-2 * v)) * Real.log (2 * (k : ℝ) + 1))) ^ P
      ≤ Real.exp (P * w) := by
    calc
      _ ≤ (1 + w) ^ P := Real.rpow_le_rpow (by positivity) (add_le_add_left hroot 1) hP
      _ = Real.exp (Real.log (1 + w) * P) := Real.rpow_def_of_pos (by positivity) _
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + w by positivity)
        nlinarith only [mul_le_mul_of_nonneg_right h hP]
  calc
    arityKernel P k v ≤ Real.exp (-z) * Real.exp (P * w) := by
      have heq : -(2 * (k : ℝ) - 4) * v = -z := by dsimp [z]; ring
      rw [arityKernel, heq]
      exact mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
    _ = Real.exp (-z + P * w) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (3 * P ^ 2 - z / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [sq_nonneg (w - 6 * P), hw']
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [z]; ring

theorem arityKernel_uniform_bound {P : ℝ} (hP : 0 ≤ P) {k : ℕ} (hk : 3 ≤ k)
    {v : ℝ} (hv : 0 ≤ v) : arityKernel P k v ≤ Real.exp (3 * P ^ 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hDecay : Real.exp (-((k : ℝ) - 2) * v) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv)
  calc
    _ ≤ Real.exp (3 * P ^ 2) * Real.exp (-((k : ℝ) - 2) * v) :=
      arityKernel_majorant hP hk hv
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hDecay (Real.exp_nonneg _)

/-- The integral of the arity-dependent kernel is bounded by `C_P/k` on
    every finite forward interval. This is the gain used in the high-order
    source estimate. -/
theorem arityKernel_integrated_gain {P : ℝ} (hP : 0 ≤ P) {k : ℕ} (hk : 3 ≤ k)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ v in (0 : ℝ)..T, arityKernel P k v) ≤ (3 * Real.exp (3 * P ^ 2)) / (k : ℝ) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  let c := (k : ℝ) - 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hBase : Continuous (fun v : ℝ =>
      1 + Real.sqrt ((1 - Real.exp (-2 * v)) * Real.log (2 * (k : ℝ) + 1))) := by fun_prop
  have hCont : Continuous (arityKernel P k) :=
    (by fun_prop : Continuous (fun v : ℝ => Real.exp (-(2 * (k : ℝ) - 4) * v))).mul
      (hBase.rpow_const (fun _ => Or.inr hP))
  have hExp : Continuous (fun v : ℝ => Real.exp (-c * v)) := by fun_prop
  calc
    _ ≤ ∫ v in (0 : ℝ)..T, Real.exp (3 * P ^ 2) * Real.exp (-c * v) := by
      apply intervalIntegral.integral_mono_on hT (hCont.intervalIntegrable 0 T)
        ((continuous_const.mul hExp).intervalIntegrable 0 T)
      exact fun _ hv => arityKernel_majorant hP hk hv.1
    _ ≤ Real.exp (3 * P ^ 2) * (1 / c) := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      simpa only [sub_zero] using exponential_kernel_mass (c := c) (t := 0) (T := T) hc
    _ ≤ _ := by
      have h := (div_le_div_iff₀ hc (show 0 < (k : ℝ) by linarith)).2
        (show (1 : ℝ) * k ≤ 3 * c by dsimp [c]; linarith)
      calc
        _ ≤ Real.exp (3 * P ^ 2) * (3 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
        _ = _ := by ring

/-- The high-order smallness requirement depends on `k` only via `k+1 ≤ Q+2`
    after the integrated transport factor cancels the arity prefactor. -/
theorem normalized_source_after_transport {Q k : ℕ} {C E K h A₁ A : ℝ}
    (hk : 0 < k) (hTop : k ≤ Q + 1) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hh : 0 ≤ h) (hEbound : E ≤ 1 / (k : ℝ))
    (hSource : 0 ≤ K * h * ((k : ℝ) + 1) + A₁ * h + A / K) :
    C * (K * h * k * ((k : ℝ) + 1) + A₁ * h * k + (A / K) * k) * E ≤
      C * (K * h * ((Q : ℝ) + 2) + A₁ * h + A / K) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hTop' : (k : ℝ) ≤ (Q : ℝ) + 1 := by exact_mod_cast hTop
  calc
    _ = C * (K * h * ((k : ℝ) + 1) + A₁ * h + A / K) * (E * k) := by ring
    _ ≤ C * (K * h * ((k : ℝ) + 1) + A₁ * h + A / K) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hSource)
      exact (le_div_iff₀ hk').mp hEbound
    _ ≤ _ := by
      rw [mul_one]
      apply mul_le_mul_of_nonneg_left _ hC
      have hMul := mul_le_mul_of_nonneg_left
        (show (k : ℝ) + 1 ≤ (Q : ℝ) + 2 by linarith) (mul_nonneg hK hh)
      linarith

end PAM4D
