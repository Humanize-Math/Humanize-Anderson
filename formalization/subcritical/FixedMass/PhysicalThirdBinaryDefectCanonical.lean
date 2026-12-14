import FixedMass.PhysicalThirdBinaryDefect
import FixedMass.PhysicalCovarianceDiagonalNorm
import FixedMass.PhysicalThirdGeneratorDecomposition
import PAM4D.TaggedThirdActualDefectNorm

/-! Express both projected binary daughters by the single ordinary
covariance remainder of the physical path. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) thirdBinaryCanonicalFinDecEq : DecidableEq (Fin 3) := Classical.decEq _

private theorem physicalBinaryDaughter_two_anchoredNorm_eq {Ω J : Type} [MeasurableSpace Ω]
    [Fintype J] (P : Measure Ω) [IsFiniteMeasure P] {t r : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (o : Bool) (hc : Fintype.card J = 1)
    (hS : ∀ a x, physicalHeatCumulant P ht (fun _ : Option J ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : Option J ↦ V) x) :
    endpointAnchoredNorm r 8 (physicalBinaryDaughter (J := J) P ht V o) =
      physicalArityProfile P ht V r 8 2 := by
  let F := physicalHeatCumulant P ht (fun _ : Option J ↦ V)
  let e := binaryDaughterEndpointEquiv (J := J) o
  have hReindex : endpointAnchoredNorm r 8 (physicalBinaryDaughter (J := J) P ht V o) =
      endpointAnchoredNorm r 8 F :=
    endpointAnchoredNorm_reindex none e.symm r 8 F (measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)) hS
  rw [hReindex]
  have h := physicalHeatCumulant_normalized_eq_arityProfile P (I := Option J) ht V hV hS r 8 2
    (by rw [Fintype.card_option,hc])
  simpa only [F,wilsonMeanProjection_cov_radius,one_mul] using h

set_option maxHeartbeats 1300000 in
theorem exists_physicalThirdBinaryDefect_canonical_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator) (q : Fin 3) (S : WilsonEndpointSplit q), S.1.card = 1 →
      (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := physicalResidualConnector m α (r^2)
      let b := physicalArityFullMass P ht V 2
      let Q := physicalArityProfile P ht V r 8 2
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder)))
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      aritySpatialScale r 3 * endpointAnchoredNorm r 8
        (fun z ↦ physicalThirdBinaryTerm P ht V K q S z-physicalThirdDiagonalTerm t K b q S z) ≤
      ENNReal.ofReal C * (Z*(2*Q+Z)) := by
  obtain ⟨C,hC,h⟩ := exists_physicalThirdBinaryDefect_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V q S hS hV hB t ht K b Q Z hSta
  let J := WilsonBlockSlot S.1
  let J' := WilsonBlockSlot (hierarchyRemaining q \ S.1)
  let F := physicalBinaryDaughter (J := J) P ht V false
  let G := physicalBinaryDaughter (J := J') P ht V true
  let F₀ (z : Option (Option (J × Bool)) → UnitTorus) := b*wilsonFullHeatDiagonal t z
  let G₀ (z : Option (Option (J' × Bool)) → UnitTorus) := b*wilsonFullHeatDiagonal t z
  let eF := thirdBinaryDaughterEndpointOrder hS
  let eG := thirdBinaryDaughterEndpointOrder (thirdBinaryComplement_card_one q S hS)
  have hCardL : Fintype.card J = 1 := (Fintype.card_coe S.1).trans hS
  have hCardR : Fintype.card J' = 1 :=
    (Fintype.card_coe (hierarchyRemaining q \ S.1)).trans (thirdBinaryComplement_card_one q S hS)
  have hD (I : Type) [Fintype I] (o : Bool) :
      Continuous (physicalBinaryDaughter (J := I) P ht V o) :=
    (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (binaryDaughterEndpointEquiv o j))
  have hDS (I : Type) [Fintype I] (o : Bool) (a : UnitTorus)
      (x : Option (Option (I × Bool)) → UnitTorus) :
      physicalBinaryDaughter P ht V o ((a+·) ∘ x) = physicalBinaryDaughter P ht V o x :=
    hSta a (x ∘ binaryDaughterEndpointEquiv o)
  have hFZ : endpointAnchoredNorm r 8 (F-F₀) = Z :=
    physicalBinaryDaughter_two_sub_diagonal_norm P ht hr hM V hV hB false hCardL hSta
  have hGZ : endpointAnchoredNorm r 8 (G-G₀) = Z :=
    physicalBinaryDaughter_two_sub_diagonal_norm P ht hr hM V hV hB true hCardR hSta
  have hFQ : endpointAnchoredNorm r 8 F = Q :=
    physicalBinaryDaughter_two_anchoredNorm_eq P ht V hV false hCardL hSta
  have hGQ : endpointAnchoredNorm r 8 G = Q :=
    physicalBinaryDaughter_two_anchoredNorm_eq P ht V hV true hCardR hSta
  have hFmass : (∫ z,wilsonEndpointRelativeProfile eF F z) = b := by
    have hh := wilsonEndpointRelativeMass_eq_global eF F (hD J false) (hDS J false)
    rw [one_pow,one_smul] at hh
    exact hh.trans (by dsimp only [F,b]; rw [integral_physicalBinaryDaughter_eq_arityFullMass,hCardL])
  have hGmass : (∫ z,wilsonEndpointRelativeProfile eG G z) = b := by
    have hh := wilsonEndpointRelativeMass_eq_global eG G (hD J' true) (hDS J' true)
    rw [one_pow,one_smul] at hh
    exact hh.trans (by dsimp only [G,b]; rw [integral_physicalBinaryDaughter_eq_arityFullMass,hCardR])
  have hPF : wilsonProjectedEndpointNorm eF r 8 t F = Z := by
    have hh := taggedWilsonCovarianceDiagonal4_sub_projected eF (r := r) ht 8 F (hD J false) (hDS J false)
    change endpointAnchoredNorm r 8
      (fun x ↦ F x-taggedWilsonCovarianceDiagonal4 eF t (∫ z,wilsonEndpointRelativeProfile eF F z) x) =
        wilsonProjectedEndpointNorm eF r 8 t F at hh
    rw [hFmass,taggedWilsonCovarianceDiagonal4_eq_full] at hh
    exact hh.symm.trans hFZ
  have hPG : wilsonProjectedEndpointNorm eG r 8 t G = Z := by
    have hh := taggedWilsonCovarianceDiagonal4_sub_projected eG (r := r) ht 8 G (hD J' true) (hDS J' true)
    change endpointAnchoredNorm r 8
      (fun x ↦ G x-taggedWilsonCovarianceDiagonal4 eG t (∫ z,wilsonEndpointRelativeProfile eG G z) x) =
        wilsonProjectedEndpointNorm eG r 8 t G at hh
    rw [hGmass,taggedWilsonCovarianceDiagonal4_eq_full] at hh
    exact hh.symm.trans hGZ
  have hG₀ : endpointAnchoredNorm r 8 G₀ ≤ Q+Z := by
    have he : G₀ = G+ -(G-G₀) := by
      funext x
      simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
      ring
    rw [he]
    refine (endpointAnchoredNorm_add_le r 8 (hD J' true).measurable).trans_eq ?_
    change endpointAnchoredNorm r 8 G + endpointAnchoredNorm r 8 (-(G-G₀)) = _
    rw [endpointAnchoredNorm_neg4,hGQ,hGZ]
  have hh := h P hm hr hr₁ hM V q S hS hV hB hSta
  change _ ≤ ENNReal.ofReal C * (endpointAnchoredNorm r 8 F*wilsonProjectedEndpointNorm eG r 8 t G +
    wilsonProjectedEndpointNorm eF r 8 t F*endpointAnchoredNorm r 8 G₀) at hh
  rw [hFQ,hPF,hPG] at hh
  unfold physicalThirdDiagonalTerm
  simp only [if_pos hS]
  refine hh.trans ((mul_le_mul_left' (add_le_add_left (mul_le_mul_left' hG₀ Z) _) _).trans_eq ?_)
  ring

end FixedMass
