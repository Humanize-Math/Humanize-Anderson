import Critical.TransitArcScalarExponents
import Critical.TransitArcScalarMixed

noncomputable section
namespace Critical.Tangent.Cubic.Ordered.Mixed
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Classical
set_option maxHeartbeats 600000

noncomputable local instance slotRaiseFintypeSetoid {V : Type*} [Fintype V] :
    Fintype (Setoid V) := diagramPartitionsFintype V
noncomputable local instance slotRaiseFintypeQuotient {V : Type*} [Fintype V] (p : Setoid V) :
    Fintype (Quotient p) := Fintype.ofFinite _

theorem estimate_ae
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : V → ℕ} (hk : Admissible k) (X : V → Ω → ℂ) (hX : ∀ i, AEStronglyMeasurable (X i) P)
    (B : V → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hLp : ∀ i, eLpNorm (X i) (k i) P ≤ ENNReal.ofReal (B i)) :
    ‖uvOrderedCumulant P X‖ ≤ cumulantWeightSum V * ∏ i, B i := by
  have hBlock (p : Setoid V) (b : Quotient p) :
      ‖∫ ω, ∏ i : UVDependentBlock p b, X i.1 ω ∂P‖ ≤ ∏ i : UVDependentBlock p b, B i.1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ ↦ hB i.1)).mp
    rw [ofReal_norm_eq_enorm, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hB i.1)]
    refine (enorm_integral_le_lintegral_enorm _).trans ((mixed
      (hk.restrict Subtype.val_injective)
      (fun i : UVDependentBlock p b ↦ X i.1) (fun i ↦ hX i.1)).trans ?_)
    exact Finset.prod_le_prod' fun i _ ↦ hLp i.1
  have hProd (p : Setoid V) : (∏ b : Quotient p, ∏ i : UVDependentBlock p b, B i.1) = ∏ i, B i :=
    (Fintype.prod_sigma (fun j : Sigma (UVDependentBlock p) ↦ B j.2.1)).symm.trans
      ((Equiv.sigmaFiberEquiv (Quotient.mk p)).prod_comp B)
  unfold uvOrderedCumulant cumulantWeightSum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_mul, norm_prod, ← hProd p]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun b _ ↦ hBlock p b))
    (norm_nonneg _)

/-- Each column may be charged at a lower moment when it is responsible
for the difference. Only one of these changes of exponent occurs at a time. -/
theorem one_discount
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {p q : V → ℕ} (hp : Admissible p)
    (hq : ∀ i, Admissible (fun j => if j = i then q j else p j))
    (X Y : V → Ω → ℂ) (hX : ∀ i, AEStronglyMeasurable (X i) P) (hY : ∀ i, AEStronglyMeasurable (Y i) P)
    {B : V → ℝ} (hB : ∀ i, 0 ≤ B i) {δ : ℝ} (hδ : 0 ≤ δ)
    (hBound : ∀ i, eLpNorm (Y i) (p i) P ≤ ENNReal.ofReal (B i))
    (hFull : ∀ i, eLpNorm (X i - Y i) (p i) P ≤ ENNReal.ofReal (B i))
    (hError : ∀ i, eLpNorm (X i - Y i) (q i) P ≤ ENNReal.ofReal (δ*B i)) :
    ‖uvOrderedCumulant P X - uvOrderedCumulant P Y‖ ≤
      (Fintype.card (V → Bool) : ℝ) * (cumulantWeightSum V * (δ * ∏ j, B j)) := by
  let Z (i : V) (b : Bool) : Ω → ℂ := if b then Y i else X i - Y i
  have hM (i : V) (b : Bool) : AEStronglyMeasurable (Z i b) P := by
    cases b
    · exact (hX i).sub (hY i)
    · exact hY i
  have hLp (i : V) (b : Bool) : eLpNorm (Z i b) (p i) P ≤ ENNReal.ofReal (B i) := by
    cases b
    · exact hFull i
    · exact hBound i
  have hLpMem (i : V) (b : Bool) : MemLp (Z i b) (p i) P :=
    ⟨hM i b, (hLp i b).trans_lt ENNReal.ofReal_lt_top⟩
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
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext
    simp
  have hC₀ : C a₀ = uvOrderedCumulant P Y := rfl
  let s := (Finset.univ : Finset (V → Bool)).erase a₀
  have hDiff : uvOrderedCumulant P X - uvOrderedCumulant P Y = ∑ a ∈ s, C a := by
    rw [hC, ← Finset.sum_erase_add _ _ (Finset.mem_univ a₀), hC₀, add_sub_cancel_right]
  have hTerm (a : V → Bool) (ha : a ∈ s) : ‖C a‖ ≤ cumulantWeightSum V * (δ * ∏ j, B j) := by
    have hNe : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    have hOne : ∃ i, a i = false := Classical.byContradiction fun hn ↦ by
      apply hNe
      funext i
      cases hb : a i with
      | false => exact (hn ⟨i, hb⟩).elim
      | true => rfl
    obtain ⟨i, hi⟩ := hOne
    let D (j : V) := if j = i then δ*B j else B j
    have hD (j : V) : 0 ≤ D j := by
      unfold D
      split
      · exact mul_nonneg hδ (hB j)
      · exact hB j
    have hu : ∏ j, D j = δ * ∏ j, B j := by
      rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i),
        show D i = δ*B i from if_pos rfl, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [← hu]
    refine estimate_ae (hq i) (fun j => Z j (a j)) (fun j => hM j (a j)) D hD ?_
    intro j
    by_cases h : j = i
    · subst j
      simp only [D,if_pos rfl,hi]
      exact hError i
    simp only [D,if_neg h]
    exact hLp j (a j)
  rw [hDiff]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hTerm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s)
    (mul_nonneg (cumulantWeightSum_nonneg V)
      (mul_nonneg hδ (Finset.prod_nonneg (fun i _ => hB i))))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem plain_drop (hn : Fintype.card ι ≤ 5) (i : ι) :
    Admissible (fun j => if j = i then 3 else 8) := by
  refine ⟨fun j => by split <;> decide,?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, ((if j = i then 3 else 8 : ℕ) : ℝ)⁻¹ =
      ∑ _j ∈ Finset.univ.erase i, (8 : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
    norm_num
  rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,if_pos rfl]
  norm_num
  have hc : ((Fintype.card ι-1:ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show Fintype.card ι-1 ≤ 4 by omega)
  linarith only [hc]

def lower (i j : ι) : ℕ := if j = i then 2 else 3

theorem marked_drop (hn : Fintype.card ι ≤ 5) (l i : ι) :
    Admissible (fun j => if j = i then lower l j else choose l j) := by
  let a := fun j : ι => if j = i then lower l j else choose l j
  refine ⟨fun j => by unfold lower choose; split_ifs <;> decide,?_⟩
  change ∑ j, (a j : ℝ)⁻¹ ≤ 1
  let S := Finset.univ.erase i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hc : S.card ≤ 4 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    omega
  by_cases h : i = l
  · subst l
    have he : ∑ j ∈ S, (a j : ℝ)⁻¹ = ∑ _j ∈ S, (8 : ℝ)⁻¹ := by
      exact Finset.sum_congr rfl fun j hj => by
        simp [a,choose,Finset.ne_of_mem_erase hj]
    change (a i : ℝ)⁻¹ + ∑ j ∈ S, (a j : ℝ)⁻¹ ≤ 1
    rw [he,Finset.sum_const,nsmul_eq_mul,show a i = 2 by simp [a,lower]]
    norm_num
    linarith only [show (S.card:ℝ) ≤ 4 by exact_mod_cast hc]
  have hl : l ∈ S := Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩
  change (a i : ℝ)⁻¹ + ∑ j ∈ S, (a j : ℝ)⁻¹ ≤ 1
  rw [← Finset.add_sum_erase _ _ hl]
  have he : ∑ j ∈ S.erase l, (a j : ℝ)⁻¹ = ∑ _j ∈ S.erase l, (8 : ℝ)⁻¹ := by
    exact Finset.sum_congr rfl fun j hj => by
      simp [a,choose,Finset.ne_of_mem_erase hj,Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
  rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hl,
    show a i = 3 by simp [a,lower,h],show a l = 4 by simp [a,choose,Ne.symm h]]
  norm_num
  linarith only [show ((S.card-1:ℕ):ℝ) ≤ 3 by exact_mod_cast (show S.card-1 ≤ 3 by omega)]

end Critical.Tangent.Cubic.Ordered.Mixed

