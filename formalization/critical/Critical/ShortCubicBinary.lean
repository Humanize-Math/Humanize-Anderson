import Critical.PairSourceEndpoint
import FixedMass.PhysicalThirdGeneratorRemainderNorm

/-! The covariance-diagonal error for a general connector, including
the anisotropic heat connector. This uses the two-daughter correction
estimate of FixedMass.PhysicalThirdBinaryDefect, with the canonical
normalization of FixedMass.PhysicalThirdBinaryDefectCanonical. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.JoinerCost
open Function MeasureTheory PAM4D FixedMass
open scoped FixedMass Classical ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) cubicFinDecEq : DecidableEq (Fin 3) := Classical.decEq _
set_option maxHeartbeats 650000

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

theorem covariance_pair {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {C r t M : ℝ} {K : UnitTorus → ℂ} (h : JoinerCost K r C)
    (ht : 0 < t) (hM : 0 ≤ M) :
      ∀ (V : Ω → UnitTorusOperator) (q : Fin 3) (S : WilsonEndpointSplit q), S.1.card = 1 →
      (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let b := physicalArityFullMass P ht V 2
      let Q := physicalArityProfile P ht V r 8 2
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder)))
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      aritySpatialScale r 3 * endpointAnchoredNorm r 8
        (fun z ↦ physicalThirdBinaryTerm P ht V K q S z-physicalThirdDiagonalTerm t K b q S z) ≤
      ENNReal.ofReal C * (Z*(2*Q+Z)) := by
  intro V q S hS hV hB b Q Z hSta
  have hr := h.positive
  let J := WilsonBlockSlot S.1
  let J' := WilsonBlockSlot (hierarchyRemaining q \ S.1)
  let F := physicalBinaryDaughter (J := J) P ht V false
  let G := physicalBinaryDaughter (J := J') P ht V true
  let F₀ (z : Option (Option (J × Bool)) → UnitTorus) := b*wilsonFullHeatDiagonal t z
  let G₀ (z : Option (Option (J' × Bool)) → UnitTorus) := b*wilsonFullHeatDiagonal t z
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
  have hG₀' : endpointAnchoredNorm r 8 G₀ ≤ Q+Z := by
    have he : G₀ = G+ -(G-G₀) := by
      funext x
      simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
      ring
    rw [he]
    refine (endpointAnchoredNorm_add_le r 8 (hD J' true).measurable).trans_eq ?_
    change endpointAnchoredNorm r 8 G + endpointAnchoredNorm r 8 (-(G-G₀)) = _
    rw [endpointAnchoredNorm_neg4,hGQ,hGZ]
  have hF := hD J false
  have hG := hD J' true
  have hFS := hDS J false
  have hGS := hDS J' true
  have hH := h.continuous
  have hF₀ : Continuous F₀ := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hG₀ : Continuous G₀ := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hF₀S : ∀ a z, F₀ (fun j ↦ a+z j) = F₀ z := fun a z ↦
    congrArg (b*·) (wilsonFullHeatDiagonal_stationary t a z)
  have hG₀S : ∀ a z, G₀ (fun j ↦ a+z j) = G₀ z := fun a z ↦
    congrArg (b*·) (wilsonFullHeatDiagonal_stationary t a z)
  let e := binaryExteriorEquiv q (Finset.mem_powerset.mp S.2)
  let R (z : WilsonBlockExterior S.1 ⊕ WilsonBlockExterior (hierarchyRemaining q \ S.1) → UnitTorus) :=
    endpointBinarySource F G K z-endpointBinarySource F₀ G₀ K z
  have hR : Measurable R :=
    (endpointBinarySource_measurable F G K hF.measurable hG.measurable hH.measurable).sub
      (endpointBinarySource_measurable F₀ G₀ K hF₀.measurable hG₀.measurable hH.measurable)
  have hRS (a : UnitTorus) (z : WilsonBlockExterior S.1 ⊕
      WilsonBlockExterior (hierarchyRemaining q \ S.1) → UnitTorus) : R (fun j ↦ a+z j) = R z := by
    unfold R
    rw [endpointBinarySource_stationary F G K hFS hGS,endpointBinarySource_stationary F₀ G₀ K hF₀S hG₀S]
  have hEq : endpointAnchoredNorm r 8 (fun z ↦ R (z ∘ e)) = endpointAnchoredNorm r 8 R :=
    endpointAnchoredNorm_reindex (q,false) e.symm r 8 R hR hRS
  have hKernel : ENNReal.ofReal (r⁻¹^2) *
      (∫⁻ d : UnitTorus,compactTorusHeatWeight 1 r 8 d*‖K d‖ₑ) ≤ ENNReal.ofReal C := by
    refine (mul_le_mul_left' h.total _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
  have hh := taggedThirdBinary22_endpoint_correction_norm (none : WilsonBlockExterior S.1) hr 8 K hH
    F F₀ G G₀ hF hF₀ hG hG₀ hFS hF₀S hGS hG₀S (ENNReal.ofReal C) hKernel
  rw [hFQ,hFZ,hGZ] at hh
  unfold physicalThirdDiagonalTerm
  simp only [if_pos hS]
  change aritySpatialScale r 3 * endpointAnchoredNorm r 8 (fun z ↦ R (z ∘ e)) ≤ _
  rw [hEq]
  refine hh.trans ((mul_le_mul_left' (add_le_add_left (mul_le_mul_left' hG₀' Z) _) _).trans_eq ?_)
  ring

end Critical.Shield.Alarm.Mass.Force.Mean.JoinerCost
