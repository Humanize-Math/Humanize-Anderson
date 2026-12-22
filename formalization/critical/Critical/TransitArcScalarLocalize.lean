import Critical.TransitArcScalarMixed

noncomputable section
namespace Critical.Tangent.Cubic.Ordered.Mixed
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Classical
set_option maxHeartbeats 370000

noncomputable local instance choiceFintypeSetoid {V : Type*} [Fintype V] :
    Fintype (Setoid V) := diagramPartitionsFintype V
noncomputable local instance choiceFintypeQuotient {V : Type*} [Fintype V] (p : Setoid V) :
    Fintype (Quotient p) := Fintype.ofFinite _

/-- Changing the slots by at most `δ` in Lᵏ changes their cumulant by a
constant depending on the arity times `δ B^(k-1)`. -/
theorem difference
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : V → ℕ} (hp : Admissible p) (X Y : V → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {B δ : ℝ} (hδ : 0 ≤ δ) (hδB : δ ≤ B)
    (hBound : ∀ i, eLpNorm (Y i) (p i) P ≤ ENNReal.ofReal B)
    (hError : ∀ i, eLpNorm (X i - Y i) (p i) P ≤ ENNReal.ofReal δ) :
    ‖uvOrderedCumulant P X - uvOrderedCumulant P Y‖ ≤
      (Fintype.card (V → Bool) : ℝ) * (cumulantWeightSum V * (δ * B ^ (Fintype.card V - 1))) := by
  let Z (i : V) (b : Bool) : Ω → ℂ := if b then Y i else X i - Y i
  let A (b : Bool) := if b then B else δ
  let k := Fintype.card V
  have hB : 0 ≤ B := hδ.trans hδB
  have hM (i : V) (b : Bool) : Measurable (Z i b) := by
    cases b
    · exact (hX i).sub (hY i)
    · exact hY i
  have hLp (i : V) (b : Bool) : eLpNorm (Z i b) (p i) P ≤ ENNReal.ofReal (A b) := by
    cases b
    · exact hError i
    · exact hBound i
  have hLpMem (i : V) (b : Bool) : MemLp (Z i b) (p i) P :=
    ⟨(hM i b).aestronglyMeasurable, (hLp i b).trans_lt ENNReal.ofReal_lt_top⟩
  have hI (a : V → Bool) (p : Setoid V) (b : Quotient p) :
      Integrable (fun ω ↦ ∏ i : UVDependentBlock p b, Z i.1 (a i.1) ω) P := by
    exact integrable (fun i : UVDependentBlock p b ↦ Z i.1 (a i.1))
      (hp.restrict Subtype.val_injective)
      (fun i ↦ hLpMem i.1 (a i.1))
  have hSum : (fun i ω ↦ ∑ b : Bool, Z i b ω) = X := by
    funext i ω
    rw [Fintype.sum_bool]
    change Y i ω + (X i ω - Y i ω) = X i ω
    abel
  let C (a : V → Bool) := uvOrderedCumulant P (fun i ↦ Z i (a i))
  let a₀ : V → Bool := fun _ ↦ true
  have hC : uvOrderedCumulant P X = ∑ a : V → Bool, C a := by
    rw [← hSum, uvOrderedCumulant_sum_choices Z hI]
  have hC₀ : C a₀ = uvOrderedCumulant P Y := rfl
  let s := (Finset.univ : Finset (V → Bool)).erase a₀
  have hDiff : uvOrderedCumulant P X - uvOrderedCumulant P Y = ∑ a ∈ s, C a := by
    rw [hC, ← Finset.sum_erase_add _ _ (Finset.mem_univ a₀), hC₀, add_sub_cancel_right]
  have hA (b : Bool) : 0 ≤ A b ∧ A b ≤ B := by
    cases b
    · exact ⟨hδ, hδB⟩
    · exact ⟨hB, le_rfl⟩
  have hTerm (a : V → Bool) (ha : a ∈ s) : ‖C a‖ ≤ cumulantWeightSum V * (δ * B ^ (k - 1)) := by
    have hNe : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    have hOne : ∃ i, a i = false := Classical.byContradiction fun hn ↦ by
      apply hNe
      funext i
      cases hb : a i with
      | false => exact (hn ⟨i, hb⟩).elim
      | true => rfl
    obtain ⟨i, hi⟩ := hOne
    have hProd : (∏ j, A (a j)) ≤ δ * B ^ (k - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ A (a j)) (Finset.mem_univ i), hi]
      change δ * (∏ j ∈ (Finset.univ : Finset V).erase i, A (a j)) ≤ _
      apply mul_le_mul_of_nonneg_left _ hδ
      refine (Finset.prod_le_prod (fun j _ ↦ (hA (a j)).1) (fun j _ ↦ (hA (a j)).2)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    exact (estimate hp (fun i ↦ Z i (a i)) (fun i ↦ hM i (a i))
      (fun i ↦ A (a i)) (fun i ↦ (hA (a i)).1) (fun i ↦ hLp i (a i))).trans
      (mul_le_mul_of_nonneg_left hProd (cumulantWeightSum_nonneg V))
  rw [hDiff]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hTerm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s)
    (mul_nonneg (cumulantWeightSum_nonneg V) (mul_nonneg hδ (pow_nonneg hB _)))

/-- Quantitative cumulant clustering from an independent approximation
to the slots in the two groups. -/
theorem separated
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : V → ℕ} (hp : Admissible p) (X Y : V → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hMom : ∀ i (n : ℕ), MemLp (Y i) n P) (L : Finset V)
    (hL : L.Nonempty) (hR : ∃ j, j ∉ L)
    (hInd : IndepFun (fun ω (i : L) ↦ Y i.1 ω) (fun ω (i : {i // i ∉ L}) ↦ Y i.1 ω) P)
    {B δ : ℝ} (hδ : 0 ≤ δ) (hδB : δ ≤ B)
    (hBound : ∀ i, eLpNorm (Y i) (p i) P ≤ ENNReal.ofReal B)
    (hError : ∀ i, eLpNorm (X i - Y i) (p i) P ≤ ENNReal.ofReal δ) :
    ‖uvOrderedCumulant P X‖ ≤
      (Fintype.card (V → Bool) : ℝ) * (cumulantWeightSum V * (δ * B ^ (Fintype.card V - 1))) := by
  have h := difference hp X Y hX hY hδ hδB hBound hError
  rwa [uvOrderedCumulant_eq_zero_of_indepFun_split Y hY hMom L hL hR hInd, sub_zero] at h

end Critical.Tangent.Cubic.Ordered.Mixed
