import FixedMass.RareMarkedCellConcentration

/-! The centered marked source can be evaluated through regional
conditional expectations, with a deterministic localization error. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem rare_marked_coloured_cell_sum_tail_of_ae_approx
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
    (X Y : ∀ j, I j → Ω → ℝ) (hY : ∀ j i, Measurable (Y j i)) (hInd : ∀ j, iIndepFun (Y j) P)
    {a M e : ℝ} (ha : 0 ≤ a) (hM : 0 < M) (he : 0 ≤ e)
    (hMom : ∀ j i (p : ℕ), 0 < p → eLpNorm (Y j i) p P ≤ ENNReal.ofReal (a+M*Real.sqrt p))
    (hMean : ∀ j i, (∫ x,X j i x ∂P) = ∫ x,Y j i x ∂P)
    (hError : ∀ j i, ∀ᵐ ω ∂P, |X j i ω-Y j i ω| ≤ e)
    (w : ∀ j, I j → ℝ) (b : J → ℝ) (hb : ∀ j, 0 ≤ b j) :
    P.real {ω | (8*a+e)*(∑ j, ∑ i, |w j i|)+(∑ j, b j) <
      |∑ j, ∑ i, w j i*(X j i ω-(∫ x,X j i x ∂P))|} ≤
      ∑ j, 2*Real.exp (-((b j)^2)/(2*∑ i, (w j i)^2*(rareMarkedCellVariance M : ℝ))) := by
  let W := ∑ j, ∑ i, |w j i|
  let H := ∑ j,b j
  let S (Z : ∀ j, I j → Ω → ℝ) (ω : Ω) : ℝ :=
    ∑ j, ∑ i,w j i*(Z j i ω-(∫ x,Z j i x ∂P))
  let A := {ω | (8*a+e)*W+H < |S X ω|}
  let B := {ω | 8*a*W+H < |S Y ω|}
  have hAe : A ≤ᵐ[P] B := by
    have hGood : ∀ᵐ ω ∂P, ∀ j i, |X j i ω-Y j i ω| ≤ e :=
      ae_all_iff.2 (fun j => ae_all_iff.2 (hError j))
    filter_upwards [hGood] with ω hGood hω
    have hEq : S X ω-S Y ω = ∑ j, ∑ i,w j i*(X j i ω-Y j i ω) := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hMean]
      ring
    have hBound : |S X ω-S Y ω| ≤ e*W := by
      rw [hEq]
      calc
        _ ≤ ∑ j, ∑ i, |w j i*(X j i ω-Y j i ω)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ j, ∑ i, |w j i| * e := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hGood j i) (abs_nonneg _)
        _ = _ := by dsimp only [W]; simp_rw [← Finset.sum_mul]; ring
    have hS : |S X ω| ≤ |S Y ω|+e*W := by
      have h := abs_add_le (S Y ω) (S X ω-S Y ω)
      rw [add_sub_cancel] at h
      exact h.trans (add_le_add_left hBound _)
    change (8*a+e)*W+H < |S X ω| at hω
    change 8*a*W+H < |S Y ω|
    linarith only [hω,hS]
  change P.real A ≤ _
  have hAB : P.real A ≤ P.real B := ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae hAe)
  exact hAB.trans (rare_marked_coloured_cell_sum_tail Y hY hInd ha hM hMom w b hb)

end FixedMass
