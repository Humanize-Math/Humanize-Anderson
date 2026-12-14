import FixedMass.PhysicalCountertermMeanPieces
import FixedMass.ShootingDriftPieces

/-! The §9.1 return argument for the actual physically screened mean.
The drift is only used on an outer-band prefix, and the inserted slope is
only used if the prefix before that insertion was in the band. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3000 in
theorem exists_physical_tuned_counterterm_of_prefix_drift_and_jump
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (hs : Monotone s) (f : UnitTorusL2)
    (hCut : ∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2)
    {cMin cMax h K D : ℝ} (hc : cMin ≤ cMax) (hh : 0 < h) (hK : K ≤ h)
    (hD : 0 ≤ D) (hBudget : ((2*n+1:ℕ):ℝ)*D < h/2) :
    let piece := physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f
    let path := joinedMeanPath piece (2*n+1)
    (∀ i < 2*n+1, ContinuousOn (uncurry (piece i)) (Icc cMin cMax ×ˢ Icc (0:ℝ) 1)) →
    h < piece 0 cMin 0 → piece 0 cMax 0 < -h →
    (∀ C ∈ Icc cMin cMax, ∀ j ≤ n, ∀ v ∈ Ioo (0:ℝ) 1,
      (∀ u ∈ Icc 0 (((2*j:ℕ):ℝ)+v), |path C u| ≤ 2*h) →
      let speed := s (j+1)-s j
      DifferentiableAt ℝ (piece (2*j) C) v ∧
        |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*K) →
    (∀ C ∈ Icc cMin cMax, ∀ j < n,
      (∀ u ∈ Icc 0 ((2*j+1:ℕ):ℝ), |path C u| ≤ 2*h) →
      ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
        |piece (2*j+1) C w-piece (2*j+1) C v| ≤ D*|w-v|) →
    ∃ C ∈ Icc cMin cMax,
      physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f (C,s (n+1)) = 0 ∧
      (∀ i < 2*n+1, ∀ v ∈ Icc (0:ℝ) 1, |piece i C v| < h) ∧
      ∀ j (hj : j ≤ n) t, t ∈ Icc (s j) (s (j+1)) →
        |physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)| < h := by
  intro piece path hCont hLeft hRight hOrd hJump
  let N := 2*n+1
  have hJoin (C : ℝ) (_ : C ∈ Icc cMin cMax) (i : ℕ) (hi : i+1 < N) : piece i C 1 = piece (i+1) C 0 :=
    physicalCountertermMeanPiece_join P L m hm hr hB strength ε ξ hξ q s f C hCut i hi
  obtain ⟨C,hC,hFinal,hBound⟩ := exists_tuned_parameter_of_piecewise_drift_and_jump
    piece s hs hc hh hK hD hBudget hJoin hCont hLeft hRight hOrd hJump
  refine ⟨C,hC,?_,hBound,?_⟩
  · have h := physicalCountertermMeanPiece_final P L m hm r₀ hB strength ε ξ hξ q s f C
    change piece (2*n) C 1 = _ at h
    exact h.symm.trans hFinal
  · intro j hj t ht
    let speed := s (j+1)-s j
    have hSpeed : 0 ≤ speed := sub_nonneg.mpr (hs (Nat.le_succ j))
    obtain ⟨v,hv,hvTime⟩ : ∃ v ∈ Icc (0:ℝ) 1, s j+speed*v = t := by
      by_cases h : speed = 0
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [h,mul_zero,add_zero]; dsimp only [speed] at h; linarith only [ht.1,ht.2,h]⟩
      · have hp : 0 < speed := lt_of_le_of_ne hSpeed (Ne.symm h)
        refine ⟨(t-s j)/speed,⟨div_nonneg (sub_nonneg.mpr ht.1) hSpeed,(div_le_one hp).2 (sub_le_sub_right ht.2 _)⟩,?_⟩
        rw [mul_comm speed,div_mul_cancel₀ _ hp.ne']
        ring
    have hJ : 2*j < N := by dsimp only [N]; omega
    have hAt := hBound (2*j) hJ v hv
    change |physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j) C v| < h at hAt
    rw [physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ hj,hvTime] at hAt
    exact hAt

end FixedMass
