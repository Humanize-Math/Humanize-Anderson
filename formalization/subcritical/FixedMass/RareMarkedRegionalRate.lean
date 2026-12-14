import FixedMass.RareMarkedRegionalConcentration
import FixedMass.RareMarkedWeightedCellLp

/-! A common sub-Gaussian threshold for the occupied colours of the
regional marked test, preserving the total absolute weight separately. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
theorem rare_marked_approx_cells_tail_of_colour
    {Ω I C : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype I] [Fintype C] (colour : I → C) (X Y : I → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hInd : ∀ c, iIndepFun (fun i : {i // colour i = c} => Y i.1) P)
    {a M e S τ : ℝ} (ha : 0 ≤ a) (hM : 0 < M) (he : 0 ≤ e) (hS : 0 < S) (hτ : 0 ≤ τ)
    (hMom : ∀ i (p : ℕ), 0 < p → eLpNorm (Y i) p P ≤ ENNReal.ofReal (a+M*Real.sqrt p))
    (hMean : ∀ i, (∫ x,X i x ∂P) = ∫ x,Y i x ∂P)
    (hError : ∀ i, ∀ᵐ ω ∂P, |X i ω-Y i ω| ≤ e)
    (w : I → ℝ) (hw₀ : ∀ i, 0 < w i) (hw : (∑ i, (w i)^2) ≤ S^2) :
    P.real {ω | (8*a+e)*(∑ i, |w i|)+((Fintype.card C:ℕ):ℝ)*
      (M*Real.sqrt (2*(rareMarkedCellVariance 1 : ℝ))*S*Real.sqrt τ) <
      |∑ i,w i*(X i ω-(∫ x,X i x ∂P))|} ≤
      2*((Fintype.card C:ℕ):ℝ)*Real.exp (-τ) := by
  classical
  let C₀ := Set.range colour
  let Ic (c : C₀) := {i // colour i = c.1}
  let V := (rareMarkedCellVariance M : ℝ)
  let b := Real.sqrt (2*V)*S*Real.sqrt τ
  have hV : 0 < V := by
    have hc : 0 < Real.sqrt (Real.log 2/32) :=
      Real.sqrt_pos.mpr (div_pos (Real.log_pos one_lt_two) (by norm_num))
    dsimp only [V,rareMarkedCellVariance]
    rw [Real.coe_toNNReal _ (by positivity)]
    positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hCount : ((Fintype.card C₀:ℕ):ℝ) ≤ ((Fintype.card C:ℕ):ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective (Subtype.val : C₀ → C) Subtype.val_injective
  let f : (Σ c, Ic c) ≃ I :=
    { toFun := fun i => i.2.1
      invFun := fun i => ⟨⟨colour i,⟨i,rfl⟩⟩,⟨i,rfl⟩⟩
      left_inv := by
        rintro ⟨⟨c,hc⟩,i,hi⟩
        change colour i = c at hi
        subst c
        rfl
      right_inv := fun _ => rfl }
  have hEq (u : I → ℝ) : (∑ c, ∑ i : Ic c,u i.1) = ∑ i,u i := by
    have h := Equiv.sum_comp f u
    rw [Fintype.sum_sigma] at h
    exact h
  have hVar (c : C₀) : 0 < (∑ i : Ic c, (w i.1)^2) ∧ (∑ i : Ic c, (w i.1)^2) ≤ S^2 := by
    have hEq' : (∑ i : Ic c, (w i.1)^2) = ∑ i ∈ Finset.univ.image (Subtype.val : Ic c → I), (w i)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    let i₀ : Ic c := ⟨c.2.choose,c.2.choose_spec⟩
    refine ⟨(sq_pos_of_pos (hw₀ i₀.1)).trans_le
      (Finset.single_le_sum (fun i _ => sq_nonneg (w i.1)) (Finset.mem_univ i₀)),?_⟩
    rw [hEq']
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (w i))).trans hw
  have hDen (c : C₀) : 2*∑ i : Ic c,(w i.1)^2*V = (2*V)*(∑ i : Ic c,(w i.1)^2) := by
    rw [← Finset.sum_mul]
    ring
  have hSq : b^2 = (2*V)*S^2*τ := by
    dsimp only [b]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*V),Real.sq_sqrt hτ]
  have hExp (c : C₀) : Real.exp (-(b^2)/(2*∑ i : Ic c,(w i.1)^2*V)) ≤ Real.exp (-τ) := by
    rw [hDen,neg_div,hSq]
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply (le_div_iff₀ (mul_pos (by positivity) (hVar c).1)).2
    calc
      _ ≤ τ*((2*V)*S^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hVar c).2 (by positivity)) hτ
      _ = _ := by ring
  have h := rare_marked_coloured_cell_sum_tail_of_ae_approx
    (I := Ic) (fun _ i => X i.1) (fun _ i => Y i.1) (fun _ i => hY i.1) (fun c => hInd c.1)
    ha hM he (fun _ i => hMom i.1) (fun _ i => hMean i.1) (fun _ i => hError i.1)
    (fun _ i => w i.1) (fun _ => b) (fun _ => hb)
  have hGrouped (ω : Ω) : (∑ c, ∑ i : Ic c,w i.1*(X i.1 ω-(∫ x,X i.1 x ∂P))) =
      ∑ i,w i*(X i ω-(∫ x,X i x ∂P)) :=
    hEq (fun i => w i*(X i ω-(∫ x,X i x ∂P)))
  simp only [hGrouped,hEq (fun i => |w i|),Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hThreshold : ((Fintype.card C₀:ℕ):ℝ)*b ≤ ((Fintype.card C:ℕ):ℝ)*
      (M*Real.sqrt (2*(rareMarkedCellVariance 1 : ℝ))*S*Real.sqrt τ) := by
    dsimp only [b,V]
    rw [rareMarkedCellVariance_sqrt_scale hM.le]
    exact mul_le_mul_of_nonneg_right hCount (by positivity)
  refine (measureReal_mono (fun ω hω => lt_of_le_of_lt (add_le_add_left hThreshold _) hω)).trans (h.trans ?_)
  refine (Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hExp c) (by norm_num))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hCount (show 0 ≤ 2*Real.exp (-τ) by positivity)).trans_eq (by ring)

end FixedMass
