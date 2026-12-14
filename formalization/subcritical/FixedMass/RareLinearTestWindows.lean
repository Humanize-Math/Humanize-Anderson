import FixedMass.RareWeightedProbeFamily

/-! Each finite set in a rational combination has a common spatial
support and its own compact window of positive heat times. -/

open Filter Function Metric PAM4D Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

theorem exists_rareLinearTest_finite_window
    (f k : ℕ → Coordinates 4 → ℝ)
    (hf : ∀ j, HasCompactSupport (f j)) (hk : ∀ j, HasCompactSupport (k j))
    (s t : ℕ → ℕ → ℝ) (s₀ t₀ : ℕ → ℝ) (hs₀ : ∀ j, 0 < s₀ j) (ht₀ : ∀ j, 0 < t₀ j)
    (hs : ∀ j, Tendsto (s j) atTop (𝓝 (s₀ j))) (ht : ∀ j, Tendsto (t j) atTop (𝓝 (t₀ j)))
    (A : Finset ℕ) :
    ∃ τ T R : ℝ, 0 < τ ∧ 0 < T ∧ 0 ≤ R ∧
      (∀ᶠ i in atTop, ∀ j ∈ A, s j i ∈ Icc τ T ∧ t j i ∈ Icc τ T) ∧
      (∀ j ∈ A, ∀ y, R < ‖y‖ → f j y = 0) ∧ (∀ j ∈ A, ∀ y, R < ‖y‖ → k j y = 0) := by
  have hSupp (g : ℕ → Coordinates 4 → ℝ) (hg : ∀ j, HasCompactSupport (g j)) (j : ℕ) :
      ∃ R ≥ 0, ∀ x, R < ‖x‖ → g j x = 0 := by
    obtain ⟨R,hR⟩ := (hg j).isBounded.subset_closedBall (0 : Coordinates 4)
    refine ⟨max R 0,le_max_right _ _,fun x hx ↦ ?_⟩
    exact not_ne_iff.mp (fun h ↦ not_le_of_gt ((le_max_left _ _).trans_lt hx)
      ((by simpa only [mem_closedBall,dist_zero_right] using hR (subset_tsupport _ h)) : ‖x‖ ≤ R))
  choose Rf hRf hFs using hSupp f hf
  choose Rk hRk hKs using hSupp k hk
  let R := ∑ j ∈ A,(Rf j+Rk j)
  let M := 1+∑ j ∈ A,((s₀ j)⁻¹+(t₀ j)⁻¹)
  let τ := M⁻¹/2
  let T := 1+∑ j ∈ A,(s₀ j+t₀ j)
  have hM : 0 < M := by
    change (0:ℝ) < 1+∑ j ∈ A,((s₀ j)⁻¹+(t₀ j)⁻¹)
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (inv_nonneg.mpr (hs₀ j).le) (inv_nonneg.mpr (ht₀ j).le))
  have hτ : 0 < τ := half_pos (inv_pos.mpr hM)
  have hT : 0 < T := by
    change (0:ℝ) < 1+∑ j ∈ A,(s₀ j+t₀ j)
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (hs₀ j).le (ht₀ j).le)
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ add_nonneg (hRf j) (hRk j)
  have hTime {j : ℕ} (hj : j ∈ A) :
      τ < s₀ j ∧ s₀ j < T ∧ τ < t₀ j ∧ t₀ j < T := by
    have h₁ : s₀ j+t₀ j ≤ ∑ j ∈ A,(s₀ j+t₀ j) :=
      Finset.single_le_sum (fun j _ ↦ add_nonneg (hs₀ j).le (ht₀ j).le) hj
    have h₂ : (s₀ j)⁻¹+(t₀ j)⁻¹ ≤ ∑ j ∈ A,((s₀ j)⁻¹+(t₀ j)⁻¹) :=
      Finset.single_le_sum (fun j _ ↦ add_nonneg (inv_nonneg.mpr (hs₀ j).le) (inv_nonneg.mpr (ht₀ j).le)) hj
    have hS : (s₀ j)⁻¹ ≤ M := by
      dsimp only [M]
      linarith only [h₂,inv_nonneg.mpr (ht₀ j).le]
    have hU : (t₀ j)⁻¹ ≤ M := by
      dsimp only [M]
      linarith only [h₂,inv_nonneg.mpr (hs₀ j).le]
    have hS' := inv_anti₀ (inv_pos.mpr (hs₀ j)) hS
    have hU' := inv_anti₀ (inv_pos.mpr (ht₀ j)) hU
    rw [inv_inv] at hS' hU'
    refine ⟨(half_lt_self (inv_pos.mpr hM)).trans_le hS',?_,
      (half_lt_self (inv_pos.mpr hM)).trans_le hU',?_⟩
    · dsimp only [T]
      linarith only [h₁,ht₀ j]
    · dsimp only [T]
      linarith only [h₁,hs₀ j]
  refine ⟨τ,T,R,hτ,hT,hR,?_,?_,?_⟩
  · refine ((Filter.eventually_all_finset A).2 fun j hj ↦ ?_)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hTime hj
    exact ((hs j).eventually (Icc_mem_nhds h₁ h₂)).and ((ht j).eventually (Icc_mem_nhds h₃ h₄))
  · intro j hj y hy
    have hh := Finset.single_le_sum (fun i _ ↦ add_nonneg (hRf i) (hRk i)) hj
    exact hFs j y ((le_add_of_nonneg_right (hRk j)).trans_lt (hh.trans_lt hy))
  · intro j hj y hy
    have hh := Finset.single_le_sum (fun i _ ↦ add_nonneg (hRf i) (hRk i)) hj
    exact hKs j y ((le_add_of_nonneg_left (hRf j)).trans_lt (hh.trans_lt hy))

end FixedMass
