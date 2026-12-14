import FixedMass.PhysicalCountertermBootstrap
import FixedMass.ContinuationMeanPrefix
import FixedMass.BoundedContinuationMeanPrefix

/-! Counterterm shooting from the cumulative physical mean band,
including every elapsed ordinary interval and inserted jump. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem exists_physical_tuned_counterterm_of_bounded_continuation_with_mean_prefix_terminal_data
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (hs : Monotone s) (f : UnitTorusL2)
    (hCut : ∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2)
    {cMin cMax h K D : ℝ} (hc : cMin ≤ cMax) (hh : 0 < h) (hK : K ≤ h)
    (hD : 0 ≤ D) (hBudget : ((2*n+1 : ℕ) : ℝ)*D < h/2) (d : ℝ → ContinuationData) :
    let piece := physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f
    (∀ i < 2*n+1, ContinuousOn (uncurry (piece i)) (Icc cMin cMax ×ˢ Icc (0:ℝ) 1)) →
    h < piece 0 cMin 0 → piece 0 cMax 0 < -h →
    (∀ C ∈ Icc cMin cMax, (d C).meanBound = 2*h ∧
      (∀ j ≤ n, (d C).meanBefore j = piece (2*j) C) ∧
      (∀ j < n, (d C).meanDuringJump j = piece (2*j+1) C) ∧ BoundedContinuationInputsWithMeanPrefix n (d C)) →
    (∀ C ∈ Icc cMin cMax, ∀ j ≤ n, ∀ v ∈ Ioo (0:ℝ) 1,
      (d C).History j → (d C).MeanPrefix j v → (d C).weakBefore j v → (d C).momentsBefore j v →
      let speed := s (j+1)-s j
      DifferentiableAt ℝ (piece (2*j) C) v ∧
        |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*K) →
    (∀ C ∈ Icc cMin cMax, ∀ j < n, (d C).Rare j →
      ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
        |piece (2*j+1) C w-piece (2*j+1) C v| ≤ D*|w-v|) →
    ∃ C ∈ Icc cMin cMax,
      physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f (C,s (n+1)) = 0 ∧
      (∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
        |physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < h) ∧
      (d C).History n ∧ (d C).MeanPrefix n 1 ∧
      (∀ v ∈ Icc (0:ℝ) 1, (d C).weakBefore n v) ∧
      (d C).momentsBefore n 1 ∧ (d C).StrictRough ((d C).tailBefore n 1) := by
  intro piece hCont hLeft hRight hData hOrd hJump
  let path := joinedMeanPath piece (2*n+1)
  have hJoin (C : ℝ) (i : ℕ) (hi : i+1 < 2*n+1) : piece i C 1 = piece (i+1) C 0 :=
    physicalCountertermMeanPiece_join P L m hm hr hB strength ε ξ hξ q s f C hCut i hi
  have hPrefix (C : ℝ) (hC : C ∈ Icc cMin cMax) (j : ℕ) (hj : j ≤ n)
      (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
      (hGood : ∀ u ∈ Icc 0 (((2*j : ℕ) : ℝ)+v), |path C u| ≤ 2*h) :
      (d C).MeanPrefix j v := by
    obtain ⟨hb,hBef,hJ,_⟩ := hData C hC
    exact continuation_meanPrefix_of_joined_path hj (hJoin C) hBef hJ hv (by simpa only [hb] using hGood)
  have hDrift (C : ℝ) (hC : C ∈ Icc cMin cMax) (j : ℕ) (hj : j ≤ n)
      (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1)
      (hGood : ∀ u ∈ Icc 0 (((2*j : ℕ) : ℝ)+v), |path C u| ≤ 2*h) :
      let speed := s (j+1)-s j
      DifferentiableAt ℝ (piece (2*j) C) v ∧
        |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*K := by
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2.le⟩
    have hP := hPrefix C hC j hj v hv' hGood
    obtain ⟨hHist,hNow⟩ := (hData C hC).2.2.2.on_mean_prefix hj hv' hP
    have hN := hNow v ⟨hv'.1,le_rfl⟩
    exact hOrd C hC j hj v hv hHist hP hN.1 hN.2.1
  have hVariation (C : ℝ) (hC : C ∈ Icc cMin cMax) (j : ℕ) (hj : j < n)
      (hGood : ∀ u ∈ Icc 0 ((2*j+1 : ℕ):ℝ), |path C u| ≤ 2*h) :
      ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
        |piece (2*j+1) C w-piece (2*j+1) C v| ≤ D*|w-v| := by
    have hGood' : ∀ u ∈ Icc 0 (((2*j : ℕ) : ℝ)+1), |path C u| ≤ 2*h := by
      simpa only [Nat.cast_add,Nat.cast_one] using hGood
    have hP := hPrefix C hC j hj.le 1 ⟨zero_le_one,le_rfl⟩ hGood'
    exact hJump C hC j hj ((hData C hC).2.2.2.before_jump hj hP)
  obtain ⟨C,hC,hZero,hAll,hBef⟩ := exists_physical_tuned_counterterm_of_prefix_drift_and_jump
    P L m hm hr hB strength ε ξ hξ q s hs f hCut hc hh hK hD hBudget hCont hLeft hRight hDrift hVariation
  obtain ⟨hb,hBefEq,hJEq,hI⟩ := hData C hC
  have hBand (i : ℕ) (hi : i < 2*n+1) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      |piece i C v| ≤ (d C).meanBound := by rw [hb]; linarith only [hh,hAll i hi v hv]
  have hP : (d C).MeanPrefix n 1 := continuation_meanPrefix_of_all_piece_bounds le_rfl hBefEq hJEq hBand
  obtain ⟨hHist,hEnd⟩ := hI.on_mean_prefix le_rfl (u := 1) ⟨zero_le_one,le_rfl⟩ hP
  exact ⟨C,hC,hZero,hBef,hHist,hP,fun v hv ↦ (hEnd v hv).1,(hEnd 1 ⟨zero_le_one,le_rfl⟩).2⟩

set_option maxHeartbeats 1300000 in
theorem exists_physical_tuned_counterterm_of_continuation_with_mean_prefix_terminal_data
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (hs : Monotone s) (f : UnitTorusL2)
    (hCut : ∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2)
    {cMin cMax h K D : ℝ} (hc : cMin ≤ cMax) (hh : 0 < h) (hK : K ≤ h)
    (hD : 0 ≤ D) (hBudget : ((2*n+1 : ℕ) : ℝ)*D < h/2) (d : ℝ → ContinuationData) :
    let piece := physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f
    (∀ i < 2*n+1, ContinuousOn (uncurry (piece i)) (Icc cMin cMax ×ˢ Icc (0:ℝ) 1)) →
    h < piece 0 cMin 0 → piece 0 cMax 0 < -h →
    (∀ C ∈ Icc cMin cMax, (d C).meanBound = 2*h ∧
      (∀ j ≤ n, (d C).meanBefore j = piece (2*j) C) ∧
      (∀ j < n, (d C).meanDuringJump j = piece (2*j+1) C) ∧ ContinuationInputsWithMeanPrefix (d C)) →
    (∀ C ∈ Icc cMin cMax, ∀ j ≤ n, ∀ v ∈ Ioo (0:ℝ) 1,
      (d C).History j → (d C).MeanPrefix j v → (d C).weakBefore j v → (d C).momentsBefore j v →
      let speed := s (j+1)-s j
      DifferentiableAt ℝ (piece (2*j) C) v ∧
        |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*K) →
    (∀ C ∈ Icc cMin cMax, ∀ j < n, (d C).Rare j →
      ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
        |piece (2*j+1) C w-piece (2*j+1) C v| ≤ D*|w-v|) →
    ∃ C ∈ Icc cMin cMax,
      physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f (C,s (n+1)) = 0 ∧
      (∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
        |physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < h) ∧
      (d C).History n ∧ (d C).MeanPrefix n 1 ∧
      (∀ v ∈ Icc (0:ℝ) 1, (d C).weakBefore n v) ∧
      (d C).momentsBefore n 1 ∧ (d C).StrictRough ((d C).tailBefore n 1) := by
  intro piece hCont hLeft hRight hData hOrd hJump
  exact exists_physical_tuned_counterterm_of_bounded_continuation_with_mean_prefix_terminal_data
    P L m hm hr hB strength ε ξ hξ q s hs f hCut hc hh hK hD hBudget d hCont hLeft hRight
    (fun C hC ↦ by
      obtain ⟨hb,hBef,hJ,hI⟩ := hData C hC
      exact ⟨hb,hBef,hJ,hI.bounded n⟩) hOrd hJump

set_option maxHeartbeats 1300000 in
theorem exists_physical_tuned_counterterm_of_continuation_with_mean_prefix
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (hs : Monotone s) (f : UnitTorusL2)
    (hCut : ∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2)
    {cMin cMax h K D : ℝ} (hc : cMin ≤ cMax) (hh : 0 < h) (hK : K ≤ h)
    (hD : 0 ≤ D) (hBudget : ((2*n+1 : ℕ) : ℝ)*D < h/2) (d : ℝ → ContinuationData) :
    let piece := physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f
    (∀ i < 2*n+1, ContinuousOn (uncurry (piece i)) (Icc cMin cMax ×ˢ Icc (0:ℝ) 1)) →
    h < piece 0 cMin 0 → piece 0 cMax 0 < -h →
    (∀ C ∈ Icc cMin cMax, (d C).meanBound = 2*h ∧
      (∀ j ≤ n, (d C).meanBefore j = piece (2*j) C) ∧
      (∀ j < n, (d C).meanDuringJump j = piece (2*j+1) C) ∧ ContinuationInputsWithMeanPrefix (d C)) →
    (∀ C ∈ Icc cMin cMax, ∀ j ≤ n, ∀ v ∈ Ioo (0:ℝ) 1,
      (d C).History j → (d C).MeanPrefix j v → (d C).weakBefore j v → (d C).momentsBefore j v →
      let speed := s (j+1)-s j
      DifferentiableAt ℝ (piece (2*j) C) v ∧
        |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*K) →
    (∀ C ∈ Icc cMin cMax, ∀ j < n, (d C).Rare j →
      ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
        |piece (2*j+1) C w-piece (2*j+1) C v| ≤ D*|w-v|) →
    ∃ C ∈ Icc cMin cMax,
      physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f (C,s (n+1)) = 0 ∧
      (∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
        |physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < h) ∧
      (d C).History n ∧ (d C).StrictRough ((d C).tailBefore n 1) := by
  intro piece hCont hLeft hRight hData hOrd hJump
  obtain ⟨C,hC,hZero,hBef,hHist,_,_,_,hStrict⟩ := exists_physical_tuned_counterterm_of_continuation_with_mean_prefix_terminal_data
    P L m hm hr hB strength ε ξ hξ q s hs f hCut hc hh hK hD hBudget d
    hCont hLeft hRight hData hOrd hJump
  exact ⟨C,hC,hZero,hBef,hHist,hStrict⟩

end FixedMass
