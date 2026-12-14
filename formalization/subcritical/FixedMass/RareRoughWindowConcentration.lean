import FixedMass.RareRoughSquareConcentration

/-! A finite physical window may cut through the colour classes of the periodic mesh. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

theorem measureReal_rareRough_window_square_sum_gt_le {Ω I C : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype C] {P : Measure Ω} [IsProbabilityMeasure P]
    (J : Finset I) (colour : I → C) (X Z : I → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i))
    (hInd : ∀ c, iIndepFun (fun i : {i // colour i = c} ↦ Z i.1) P)
    {a M e H : ℝ} (ha : 0 ≤ a) (hM : 0 < M) (he : 0 ≤ e)
    (hLoc : ∀ i, ∀ᵐ ω ∂P, |X i ω-Z i ω| ≤ e)
    (hMom : ∀ i (p : ℕ), 0 < p → eLpNorm (Z i) p P ≤ ENNReal.ofReal (a+M*Real.sqrt p)) :
    P.real {ω | 3*((Fintype.card C : ℝ)*H+(16*a^2+e^2)*(J.card : ℝ)) <
      ∑ i ∈ J, (X i ω)^2} ≤
      (Fintype.card C : ℝ)*(1+2*Real.exp 1)^J.card*Real.exp (-rareRoughSquareExponent M*H) := by
  classical
  let Ic (c : C) := {i : ↥J // colour i.1 = c}
  let toFull (c : C) (i : Ic c) : {i // colour i = c} := ⟨i.1.1,i.2⟩
  have hInj (c : C) : Injective (toFull c) := by
    intro i j h
    have h' : i.1.1 = j.1.1 := congrArg (fun u : {u : I // colour u = c} => u.1) h
    exact Subtype.ext (Subtype.ext h')
  have hWinInd (c : C) : iIndepFun (fun i : Ic c ↦ Z i.1.1) P :=
    (hInd c).precomp (hInj c)
  let f : (Σ c, Ic c) ≃ ↥J :=
    { toFun := fun i => i.2.1
      invFun := fun i => ⟨colour i.1,⟨i,rfl⟩⟩
      left_inv := by
        rintro ⟨c,i,hi⟩
        subst c
        rfl
      right_inv := fun _ => rfl }
  have hCount : (∑ c, Fintype.card (Ic c)) = J.card := by
    rw [← Fintype.card_sigma,Fintype.card_congr f,Fintype.card_coe]
  have hOneCount (c : C) : Fintype.card (Ic c) ≤ J.card :=
    (Finset.single_le_sum (f := fun c => Fintype.card (Ic c)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans_eq hCount
  have hSum (ω : Ω) : (∑ c, ∑ i : Ic c, (X i.1.1 ω)^2) = ∑ i ∈ J, (X i ω)^2 := by
    have h := Equiv.sum_comp f (fun i => (X i.1 ω)^2)
    rw [Fintype.sum_sigma] at h
    exact h.trans (Finset.sum_attach J (fun i => (X i ω)^2))
  have hMain := measureReal_rareRough_coloured_square_sum_gt_le
    (fun c (i : Ic c) => X i.1.1) (fun c (i : Ic c) => Z i.1.1)
    (fun _ i => hZ i.1.1) hWinInd ha hM he
    (fun _ i => hLoc i.1.1) (fun _ i => hMom i.1.1) (fun _ => H)
  dsimp only at hMain
  simp_rw [hCount,hSum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hMain
  refine hMain.trans ?_
  calc
    _ ≤ ∑ _ : C, (1+2*Real.exp 1)^J.card*Real.exp (-rareRoughSquareExponent M*H) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [Real.exp_pos (1:ℝ)]) (hOneCount c)) (Real.exp_nonneg _)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end FixedMass
