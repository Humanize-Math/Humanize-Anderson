import PAM4D.WickComponents
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators Classical

noncomputable section

namespace PAM4D

variable {V R 𝕜 : Type*} [Fintype V] [CommRing R] [CommRing 𝕜] [Algebra 𝕜 R]

noncomputable local instance cumulantExpansionPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance cumulantExpansionBlocks (p : Setoid V) : Fintype (Quotient p) :=
  Fintype.ofFinite (Quotient p)

private abbrev CumulantBlock (p : Setoid V) (b : Quotient p) := {v : V // Quotient.mk p v = b}

/-- Exact moment–cumulant expression for a finite collection of variables,
    with a coefficientwise linear expectation. -/
def finiteMomentCumulant (E : R →ₗ[𝕜] 𝕜) (X : V → R) : 𝕜 :=
  ∑ p : Setoid V, (diagramPartitionWeight p : 𝕜) *
    ∏ b : Quotient p, E (∏ v : CumulantBlock p b, X v.1)

private def cumulantBlockChoices (J : V → Type*) (p : Setoid V) :
    (∀ (b : Quotient p) (v : CumulantBlock p b), J v.1) ≃ (∀ v, J v) where
  toFun a v := a (Quotient.mk p v) ⟨v, rfl⟩
  invFun a _ v := a v.1
  left_inv a := by
    funext b v
    rcases v with ⟨v, rfl⟩
    rfl
  right_inv _ := rfl

/-- Expanding any finite sum at each vertex expands the cumulant into all
    simultaneous word choices. The proof uses the actual finite partitions
    and preserves every independent choice inside every block. -/
theorem finiteMomentCumulant_sum_choices {J : V → Type*} [∀ v, Fintype (J v)]
    (E : R →ₗ[𝕜] 𝕜) (X : (v : V) → J v → R) :
    finiteMomentCumulant E (fun v => ∑ j : J v, X v j) =
      ∑ a : ∀ v, J v, finiteMomentCumulant E (fun v => X v (a v)) := by
  have hBlock (p : Setoid V) :
      (∏ b : Quotient p, E (∏ v : CumulantBlock p b, ∑ j : J v.1, X v.1 j)) =
        ∑ a : ∀ v, J v, ∏ b : Quotient p, E (∏ v : CumulantBlock p b, X v.1 (a v.1)) := by
    simp_rw [Fintype.prod_sum, map_sum]
    rw [Fintype.prod_sum]
    rw [← (cumulantBlockChoices J p).sum_comp (fun a =>
      ∏ b : Quotient p, E (∏ v : CumulantBlock p b, X v.1 (a v.1)))]
    refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => congrArg E ?_
    refine Finset.prod_congr rfl fun v _ => ?_
    rcases v with ⟨v, rfl⟩
    rfl
  simp_rw [finiteMomentCumulant, hBlock, Finset.mul_sum]
  exact Finset.sum_comm

/-- A word from a vertex retained through the stated noncommutative
    Neumann length. Its entries specify Gaussian versus bare insertions. -/
abbrev UVVertexWord (M : ℕ) := Σ j : Fin (M + 1), Fin (j.1 + 1) → Bool

/-- Expanding the actual finite inverse at each slot gives one independent
    ordered potential word per cumulant slot. The endpoint evaluations may
    be any additive maps from the operator algebra. -/
theorem finiteVertex_cumulant_word_expansion {S : Type*} [Ring S]
    (E : R →ₗ[𝕜] 𝕜) (M : V → ℕ) (A B K : V → S) (L : V → S →+ R) :
    finiteMomentCumulant E (fun v => L v (finiteVertex (M v + 1) (A v + B v) (K v))) =
      ∑ w : (v : V) → UVVertexWord (M v), finiteMomentCumulant E (fun v =>
        L v (uvPotentialWord (A v) (B v) (K v) (w v).1.1 (w v).2)) := by
  have hWord (v : V) : L v (finiteVertex (M v + 1) (A v + B v) (K v)) =
      ∑ w : UVVertexWord (M v), L v (uvPotentialWord (A v) (B v) (K v) w.1.1 w.2) := by
    rw [uvFiniteVertex_words, Fintype.sum_sigma]
    simp only [map_sum, Sigma.fst, Sigma.snd]
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ w : Fin (j + 1) → Bool,
      L v (uvPotentialWord (A v) (B v) (K v) j w)) (M v + 1)).symm
  simp_rw [hWord]
  exact finiteMomentCumulant_sum_choices E _

end PAM4D
