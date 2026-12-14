import FixedMass.PhysicalOrdinaryMultiscaleWindows

/-! Integer windows suffice for the countable rare-event selection. -/

open Filter MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem physicalRoughPolyLog_natCeil_le (η : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    physicalRoughPolyLog η (⌈M⌉₊ : ℕ) ≤ 2*physicalRoughPolyLog η M := by
  have hM₀ := zero_le_one.trans hM
  have hc : (2 : ℝ)+(⌈M⌉₊ : ℕ) ≤ (2+M)*2 := by
    linarith only [(Nat.ceil_lt_add_one hM₀).le,hM]
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2+(⌈M⌉₊ : ℕ)) hc
  rw [Real.log_mul (by positivity : (2+M)≠0) (by norm_num : (2:ℝ)≠0)] at hl
  have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₃ : 0 ≤ Real.log (2+M) := Real.log_nonneg (by linarith only [hM])
  unfold physicalRoughPolyLog
  linarith only [hl,h₂,h₃,abs_nonneg (Real.log η)]

theorem physicalRoughWindowCells_mono_window (N : ℕ) (z : UnitTorus) {r ρ M M' : ℝ}
    (hr : 0 ≤ r) (hM : M ≤ M') :
    physicalRoughWindowCells N z r ρ M ⊆ physicalRoughWindowCells N z r ρ M' := by
  classical
  intro i hi
  simp only [physicalRoughWindowCells,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hM hr) _)

theorem physicalRoughWindowCells_nat_bounds_to_real
    (N : ℕ → ℕ) (z : ℕ → UnitTorus) (r ρ : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (F : ∀ n, (Fin 4 → Fin (N n)) → ℝ) {C η : ℝ} (hC : 0 ≤ C)
    (hNat : ∀ M : ℕ, ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N n) (z n) (r n) (ρ n) M, (F n i)^2) ≤
        C*(physicalRoughPolyLog η M)^4) :
    ∀ M ≥ 1, ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N n) (z n) (r n) (ρ n) M, (F n i)^2) ≤
        (16*C)*(physicalRoughPolyLog η M)^4 := by
  intro M hM
  let k := ⌈M⌉₊
  filter_upwards [hNat k] with n hn
  have hSub := physicalRoughWindowCells_mono_window (N n) (z n) (ρ := ρ n) (hr n) (Nat.le_ceil M)
  have hLog := physicalRoughPolyLog_natCeil_le η hM
  have hLog₀ := zero_le_one.trans (one_le_physicalRoughPolyLog η (Nat.cast_nonneg k))
  calc
    _ ≤ ∑ i ∈ physicalRoughWindowCells (N n) (z n) (r n) (ρ n) k, (F n i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun i _ _ ↦ sq_nonneg (F n i)
    _ ≤ _ := hn
    _ ≤ C*(2*physicalRoughPolyLog η M)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog₀ hLog _) hC
    _ = _ := by ring

end FixedMass
