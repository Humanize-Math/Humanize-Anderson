import Critical.SpatialFourthSolve

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance annFreeGradRecursionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annFreeGradRecursionProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


open scoped ContinuousMap
variable {k J : ℕ} {D δ : ℝ} {a : ℕ → ℝ}
  {F Q U : ℕ → C(UnitTorus,ℝ)} {V : ℕ → ℕ → C(UnitTorus,ℝ)}

variable {L : ℕ → ℕ → ℝ}

/-- The sum of the coefficients in each row controls the contribution
from shorter scales, uniformly in the number of earlier layers. -/
theorem sum_layers (Z : ℕ → ℕ → Set UnitTorus) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (ht : ∀ j < k, 0 < a j) (he : ∀ j < k, Z 0 j = ∅)
    (hL : ∀ j < k, ∀ i < j, 0 ≤ L i j)
    (hs : ∀ j < k, (∑ i ∈ Finset.range j, L i j) ≤ D)
    (hf : ∀ j < k, Q j = U j + ∑ i ∈ Finset.range j, V i j)
    (hu : ∀ j < k, energy (U j) / a j ≤ B)
    (hv : ∀ (n j : ℕ), j < k → ∀ i < j,
      restricted (Z (n+1) j) (V i j) / a j ≤
        L i j * (restricted (Z n i) (Q i) / a i) + C) :
    ∀ n j : ℕ, j < k → restricted (Z n j) (Q j) / a j ≤ (1+D)^n*(B+k*C) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [he j hj,restricted_zero,zero_div]
    positivity
  | succ n ih =>
    intro j hj
    let P := (1+D)^n*(B+k*C)
    have hP : 0 ≤ P := by unfold P; positivity
    have hc : B + k*C ≤ P :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_right hD))
    have ht' := ht j hj
    have hg (i : ℕ) (hi : i ∈ Finset.range j) :
        restricted (Z (n+1) j) (V i j) / a j ≤ L i j * P + C := by
      have hk := Finset.mem_range.mp hi
      exact (hv n j hj i hk).trans (add_le_add (mul_le_mul_of_nonneg_left
        (ih i (hk.trans hj)) (hL j hj i hk)) le_rfl)
    rw [hf j hj]
    refine (div_le_div_of_nonneg_right ((restricted_add _ _ _).trans
      (add_le_add (restricted_le _ _) (restricted_sum _ _ _))) ht'.le).trans ?_
    rw [add_div,Finset.sum_div]
    refine (add_le_add (hu j hj) (Finset.sum_le_sum hg)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    refine (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right (hs j hj) hP)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hC))).trans ?_
    rw [pow_succ]
    unfold P at *
    linarith only [hc]

theorem solve_summed (Z : ℕ → ℕ → Set UnitTorus) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : ∀ j < k, 0 < a j) (he : ∀ j < k, Z 0 j = ∅)
    (hl : ∀ j < k, Z (J+1) j = Set.univ)
    (hL : ∀ j < k, ∀ i < j, 0 ≤ L i j)
    (hw : ∀ j < k, (∑ i ∈ Finset.range j, L i j) ≤ D)
    (hf : ∀ j < k, Q j = U j + ∑ i ∈ Finset.range j, V i j)
    (hu : ∀ j < k, energy (U j) / a j ≤ B)
    (hv : ∀ (n j : ℕ), j < k → ∀ i < j,
      restricted (Z (n+1) j) (V i j) / a j ≤
        L i j * (restricted (Z n i) (Q i) / a i) + (C + δ*(energy (Q i) / a i)))
    (hs : (1+D)^(J+1)*k*δ ≤ 1/2) :
    ∀ j < k, energy (Q j) / a j ≤ 2*(1+D)^(J+1)*(B+k*C) := by
  intro j hj
  let Y (l : ℕ) := energy (Q l)/a l
  obtain ⟨l,hl',hy⟩ := Finset.exists_max_image (Finset.range k) Y
    ⟨j,Finset.mem_range.mpr hj⟩
  have hk := Finset.mem_range.mp hl'
  have hn : 0 ≤ Y l := div_nonneg (energy_nn _) (ht _ hk).le
  refine (hy j (Finset.mem_range.mpr hj)).trans (gain_small hn ?_ hs)
  have hc : 0 ≤ C + δ*Y l := by positivity
  have hh := sum_layers Z hD hB hc ht he hL hw hf hu (fun n t h i hi =>
    (hv n t h i hi).trans (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hy i (Finset.mem_range.mpr (hi.trans h))) hδ)))) (J+1) l hk
  rw [hl _ hk,restricted_all] at hh
  exact hh

end Gate
end Critical.Shield.Spatial
