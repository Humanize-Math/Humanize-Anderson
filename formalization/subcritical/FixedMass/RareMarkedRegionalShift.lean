import FixedMass.RareMarkedRegionalRate

/-! A deterministic kernel term may be removed from each cell before
estimating its moment. The same centering cancels that term in the sum. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2300000 in
theorem rare_marked_approx_cells_tail_of_shifted_raw
    {Ω I C : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype I] [Fintype C]
    (colour : I → C) (X Y : I → Ω → ℝ) (d : I → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXI : ∀ i, Integrable (X i) P) (hYI : ∀ i, Integrable (Y i) P)
    (hInd : ∀ c, iIndepFun (fun i : {i // colour i = c} => Y i.1) P)
    {M e S τ : ℝ} (hM : 0 < M) (he : 0 ≤ e) (hS : 0 < S) (hτ : 0 ≤ τ)
    (hMom : ∀ i (p : ℕ), 0 < p → eLpNorm (fun ω => X i ω-d i) p P ≤ ENNReal.ofReal (M*Real.sqrt p))
    (hMean : ∀ i, (∫ x,X i x ∂P) = ∫ x,Y i x ∂P)
    (hError : ∀ i, ∀ᵐ ω ∂P, |X i ω-Y i ω| ≤ e)
    (w : I → ℝ) (hw₀ : ∀ i, 0 < w i) (hw : (∑ i, (w i)^2) ≤ S^2) :
    P.real {ω | (9*e)*(∑ i, |w i|)+((Fintype.card C:ℕ):ℝ)*
      (M*Real.sqrt (2*(rareMarkedCellVariance 1 : ℝ))*S*Real.sqrt τ) <
      |∑ i,w i*(X i ω-(∫ x,X i x ∂P))|} ≤
      2*((Fintype.card C:ℕ):ℝ)*Real.exp (-τ) := by
  let X' (i : I) (ω : Ω) := X i ω-d i
  let Y' (i : I) (ω : Ω) := Y i ω-d i
  have hY' (i : I) : Measurable (Y' i) := (hY i).sub_const _
  have hInd' (c : C) : iIndepFun (fun i : {i // colour i = c} => Y' i.1) P :=
    (hInd c).comp (fun i x => x-d i.1) (fun _ => measurable_id.sub_const _)
  have hMeanX (i : I) : (∫ x,X' i x ∂P) = (∫ x,X i x ∂P)-d i := by
    simp only [X',integral_sub (hXI i) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
  have hMeanY (i : I) : (∫ x,Y' i x ∂P) = (∫ x,Y i x ∂P)-d i := by
    simp only [Y',integral_sub (hYI i) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
  have hMean' (i : I) : (∫ x,X' i x ∂P) = ∫ x,Y' i x ∂P := by rw [hMeanX,hMeanY,hMean]
  have hError' (i : I) : ∀ᵐ ω ∂P, |X' i ω-Y' i ω| ≤ e :=
    (hError i).mono fun ω hω => by simpa only [X',Y',sub_sub_sub_cancel_right] using hω
  have hMom' (i : I) (p : ℕ) (hp : 0 < p) : eLpNorm (Y' i) p P ≤ ENNReal.ofReal (e+M*Real.sqrt p) := by
    let E (ω : Ω) := Y i ω-X i ω
    have hE : Measurable E := (hY i).sub (hX i)
    have hEv : ∀ᵐ ω ∂P, ‖E ω‖ ≤ e :=
      (hError i).mono fun ω hω => by simpa only [E,Real.norm_eq_abs,abs_sub_comm] using hω
    have hEp : eLpNorm E p P ≤ ENNReal.ofReal e := by
      simpa only [measure_univ,ENNReal.one_rpow,one_mul] using eLpNorm_le_of_ae_bound (p := (p:ℝ≥0∞)) (μ := P) hEv
    have hEq : Y' i = X' i + E := by funext ω; dsimp only [Y',X',E,Pi.add_apply]; ring
    have hp₁ : (1:ℝ≥0∞) ≤ p := by exact_mod_cast hp
    rw [hEq]
    refine ((eLpNorm_add_le ((hX i).sub_const _).aestronglyMeasurable hE.aestronglyMeasurable hp₁).trans
      (add_le_add (hMom i p hp) hEp)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) he,add_comm]
  have h := rare_marked_approx_cells_tail_of_colour colour X' Y' hY' hInd' he hM he hS hτ
    hMom' hMean' hError' w hw₀ hw
  have hShift (i : I) (ω : Ω) : X' i ω-(∫ x,X' i x ∂P) = X i ω-(∫ x,X i x ∂P) := by
    rw [hMeanX]
    dsimp only [X']
    ring
  simpa only [hShift,show 8*e+e = 9*e by ring] using h

end FixedMass
