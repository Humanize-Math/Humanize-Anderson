import PaperAlignment.ShapeBubbleSlope

/-! The continuum shape derivative at every elliptic reference in the
finite-part neighbourhood, including the two ends of the segment. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}

variable {ℓ : ℝ}

def planeNodes (ℓ : ℝ) (Q : Entries) : Fin 5 → ℝ :=
  fun i => bubble (sample m n i) ℓ Q

theorem plane_value (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior) (hℓ : 1 ≤ ℓ) :
    bubble (segment m n t ht) ℓ Q = polynomial (planeNodes m n ℓ Q) t := by
  simp only [planeNodes,polynomial,bubble_eq _ hℓ (interior_cube hQ),
    at_cutoff m n ht (interior_cube hQ) (one_le_pow₀ hℓ),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem uniform_nodes (K : Fin 5 → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, K i ≤ C := by
  have hn : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ |K i| := fun i _ => abs_nonneg _
  exact ⟨1 + ∑ i, |K i|, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hn),
    fun i => (le_abs_self _).trans ((Finset.single_le_sum hn (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))⟩

theorem plane_error :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ ≥ 1, ∀ Q ∈ interior,
      (∀ t ∈ Icc (0:ℝ) 1,
        |slope (planeNodes m n ℓ Q) t - finiteSpeed m n Q t| ≤ K/ℓ^2) ∧
      ∀ a b, ∀ ha : a ∈ Icc (0:ℝ) 1, ∀ hb : b ∈ Icc (0:ℝ) 1, a ≤ b →
        |(bubble (segment m n b hb) ℓ Q - B (segment m n b hb) Q) -
         (bubble (segment m n a ha) ℓ Q - B (segment m n a ha) Q)| ≤ K/ℓ^2 * (b-a) := by
  choose D _ hD using fun i => B_error (sample m n i)
  obtain ⟨C,hC,h⟩ := uniform_nodes D
  obtain ⟨W,hW,hw⟩ := change_bound
  refine ⟨W*C,mul_pos hW hC,?_⟩
  intro ℓ hℓ Q hQ
  have hs : ∀ t ∈ Icc (0:ℝ) 1,
      |slope (planeNodes m n ℓ Q) t - finiteSpeed m n Q t| ≤ W*C/ℓ^2 := by
    intro t ht
    rw [mul_div_assoc]
    refine slope_bound (c := d Q * Real.log ℓ) (hw t ht) (by positivity) ?_
    intro i
    have H := hD i ℓ hℓ 0 Q hQ
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,loss,pow_zero,
      Nat.factorial_zero,Nat.cast_one,one_mul] at H
    exact H.trans (div_le_div_of_nonneg_right (h i) (sq_nonneg _))
  refine ⟨hs,?_⟩
  intro a b ha hb hab
  rw [plane_value m n hb hQ hℓ,plane_value m n ha hQ hℓ,
    finite_value m n ha hQ,finite_value m n hb hQ]
  exact step_bound (v := finiteNodes m n Q) hs ha hb hab

end Critical.TwoLoop.Return.FinitePart.Mixing
end
