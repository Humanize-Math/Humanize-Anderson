import FixedMass.PhysicalMeanPieceContinuity
import FixedMass.PhysicalTerminalScheduleGap

/-! The entry gap gives every continuity premise of counterterm shooting. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalCountertermContinuityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1600000 in
theorem physicalCountertermMeanPiece_continuousOn_of_entry_gap
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr₀ : 0 < r₀) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (hs : Monotone s)
    (f : UnitTorusL2) {cMin cMax δ : ℝ} (hδ : 0 < δ)
    (hCut : ∀ i : Fin n, Real.exp (s (i.val+1))*r₀ = (q i).radius)
    (hRatio : ∀ j ≤ n, (Real.exp (s (j+1))*r₀)^2 ≤ (1+δ/2)*(Real.exp (s j)*r₀)^2)
    (hEntry : ∀ C ∈ Icc cMin cMax, ∀ j (hj : j ≤ n), ∀ p,
      physicalScreeningGapAt m hm (mul_pos (Real.exp_pos (s j)) hr₀) (3*δ)
        ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ)
          (q ∘ Fin.castLE hj)).operator p)) :
    ∀ i < 2*n+1, ContinuousOn
      (uncurry (physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f i))
      (Icc cMin cMax ×ˢ Icc (0:ℝ) 1) := by
  intro i hi
  let j := i/2
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have hI : i=2*j := by dsimp only [j]; omega
    have hj : j ≤ n := by omega
    let T (a : ℝ × ℝ) := (a.1,s j+(s (j+1)-s j)*a.2)
    have hT : Continuous T := continuous_fst.prodMk
      (continuous_const.add (continuous_const.mul continuous_snd))
    have hStep := hs (show j ≤ j+1 by omega)
    have hMaps : MapsTo T (Icc cMin cMax ×ˢ Icc (0:ℝ) 1) (Icc cMin cMax ×ˢ Icc (s j) (s (j+1))) := by
      intro x hx
      refine ⟨hx.1,?_,?_⟩
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hStep) hx.2.1)
      · have hb := mul_le_mul_of_nonneg_left hx.2.2 (sub_nonneg.mpr hStep)
        dsimp only [T]
        linarith only [hb]
    have hC := physicalNormalizedMean_continuousOn_of_entry_gap (P := P) L m hm hr₀ hB strength ε ξ hξ
      (q ∘ Fin.castLE hj) f hStep hδ (hRatio j hj) (fun C hC p ↦ hEntry C hC j hj p)
    rw [hI]
    refine (hC.comp hT.continuousOn hMaps).congr ?_
    intro x _
    exact physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ hj q s f x.1 x.2
  · have hI : i=2*j+1 := by dsimp only [j]; omega
    have hj : j < n := by omega
    let q' := physicalStagePrefix q ⟨j,hj⟩
    have hQ : q' (Fin.last j) = q ⟨j,hj⟩ := congrArg q (Fin.ext rfl)
    have hPre : q' ∘ Fin.castSucc = q ∘ Fin.castLE hj.le := by funext l; exact congrArg q (Fin.ext rfl)
    have hRad : Real.exp (s (j+1))*r₀ = (q' (Fin.last j)).radius := (hCut ⟨j,hj⟩).trans (congrArg ScreeningRadius.radius hQ).symm
    have hp (C : ℝ) (hC : C ∈ Icc cMin cMax) (p : Ω × (Fin j → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (q' (Fin.last j)).radius_pos δ
          ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ)
            (q' ∘ Fin.castSucc)).operator p) := by
      have h := physicalScreeningGapAt_between hm (mul_pos (Real.exp_pos (s j)) hr₀)
        (mul_pos (Real.exp_pos (s (j+1))) hr₀) hδ
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hs (show j ≤ j+1 by omega))) hr₀.le)
        (hRatio j hj.le) _ (hEntry C hC j hj.le p)
      rw [hPre]
      exact (physicalScreeningGapAt_congr_radius hm hRad _).mp h
    have hq' : q' = q ∘ Fin.castLE hj := by funext l; exact congrArg q (Fin.ext rfl)
    have hpost (C : ℝ) (hC : C ∈ Icc cMin cMax) (p : Ω × (Fin (j+1) → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (q' (Fin.last j)).radius_pos δ
          ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ) q').operator p) := by
      have h := hEntry C hC (j+1) hj p
      have h' := (physicalScreeningGapAt_congr_radius hm
        (hs := (q' (Fin.last j)).radius_pos) hRad _).mp h
      have hs' : δ/(q' (Fin.last j)).radius^2 ≤ (3*δ)/(q' (Fin.last j)).radius^2 :=
        div_le_div_of_nonneg_right (by linarith only [hδ]) (sq_nonneg _)
      have he : physicalScreeningGapAt m hm (q' (Fin.last j)).radius_pos δ
          ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ)
            (q ∘ Fin.castLE hj)).operator p) :=
        fun u ↦ (mul_le_mul_of_nonneg_right hs' (sq_nonneg _)).trans (h' u)
      have hOp : (physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ) q').operator p =
          (physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ)
            (q ∘ Fin.castLE hj)).operator p := congrArg (fun Q ↦
        (physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ) Q).operator p) hq'
      rwa [hOp]
    have hC := physicalInsertedMeanPath_continuousOn_of_endpoint_gaps (P := P) L m hm q' f hB strength ε ξ hξ hδ hp hpost
    rw [hI]
    refine hC.congr ?_
    intro x _
    exact physicalCountertermMeanPiece_odd P L m hm r₀ hB strength ε ξ hξ hj q s f x.1 x.2

end FixedMass
