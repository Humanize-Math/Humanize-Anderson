import FixedMass.PhysicalThirdDiagonalChannel
import FixedMass.PhysicalBinaryMassByArity
import FixedMass.OrdinaryCumulantHierarchyPower

/-! The quantitative error from replacing each actual binary covariance
daughter by its own heat diagonal. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) thirdBinaryDefectFinDecEq : DecidableEq (Fin 3) := Classical.decEq _

theorem thirdBinaryComplement_card_one (q : Fin 3) (S : WilsonEndpointSplit q) (hS : S.1.card = 1) :
    (hierarchyRemaining q \ S.1).card = 1 := by
  have h : (hierarchyRemaining q \ S.1).card+S.1.card = 2 :=
    (Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp S.2)).trans (hierarchyRemaining_card q)
  omega

set_option maxHeartbeats 1300000 in
theorem exists_physicalThirdBinaryDefect_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator) (q : Fin 3) (S : WilsonEndpointSplit q) (hS : S.1.card = 1),
      (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let F := physicalBinaryDaughter (J := WilsonBlockSlot S.1) P ht V false
      let G := physicalBinaryDaughter (J := WilsonBlockSlot (hierarchyRemaining q \ S.1)) P ht V true
      let eF := thirdBinaryDaughterEndpointOrder hS
      let eG := thirdBinaryDaughterEndpointOrder (thirdBinaryComplement_card_one q S hS)
      let H := physicalResidualConnector m α (r^2)
      let b := physicalArityFullMass P ht V 2
      let F₀ (z : Option (WilsonBlockExterior S.1) → UnitTorus) := b*wilsonFullHeatDiagonal t z
      let G₀ (z : Option (WilsonBlockExterior (hierarchyRemaining q \ S.1)) → UnitTorus) :=
        b*wilsonFullHeatDiagonal t z
      let e := binaryExteriorEquiv q (Finset.mem_powerset.mp S.2)
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      aritySpatialScale r 3 * endpointAnchoredNorm r 8
        (fun z ↦ endpointBinarySource F G H (z ∘ e)-endpointBinarySource F₀ G₀ H (z ∘ e)) ≤
      ENNReal.ofReal C * (endpointAnchoredNorm r 8 F * wilsonProjectedEndpointNorm eG r 8 t G +
        wilsonProjectedEndpointNorm eF r 8 t F * endpointAnchoredNorm r 8 G₀) := by
  obtain ⟨C,hC,hConn⟩ := exists_physicalResidualConnector_bound hα.le hα' 8
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V q S hS hV hB t ht F G eF eG H b F₀ G₀ e hS'
  let dL := binaryDaughterEndpointEquiv (J := WilsonBlockSlot S.1) false
  let dR := binaryDaughterEndpointEquiv (J := WilsonBlockSlot (hierarchyRemaining q \ S.1)) true
  have hF : Continuous F :=
    (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (dL j))
  have hG : Continuous G :=
    (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ ↦ hV) (fun _ ↦ hB)).comp
      (continuous_pi fun j ↦ continuous_apply (dR j))
  have hFS : ∀ a z, F (fun j ↦ a+z j) = F z := fun a z ↦ hS' a (z ∘ dL)
  have hGS : ∀ a z, G (fun j ↦ a+z j) = G z := fun a z ↦ hS' a (z ∘ dR)
  have hα₁ : α < 1 / 2 := by linarith
  have hH : Continuous H := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα₁ (sq_pos_of_pos hr))))
  have hF₀ : Continuous F₀ := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hG₀ : Continuous G₀ := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hF₀S : ∀ a z, F₀ (fun j ↦ a+z j) = F₀ z := fun a z ↦
    congrArg (b*·) (wilsonFullHeatDiagonal_stationary t a z)
  have hG₀S : ∀ a z, G₀ (fun j ↦ a+z j) = G₀ z := fun a z ↦
    congrArg (b*·) (wilsonFullHeatDiagonal_stationary t a z)
  have hmF : (∫ z, wilsonEndpointRelativeProfile eF F z) = b := by
    have h := wilsonEndpointRelativeMass_eq_global eF F hF hFS
    rw [one_pow,one_smul] at h
    exact h.trans (by
      dsimp only [F,b]
      rw [integral_physicalBinaryDaughter_eq_arityFullMass,Fintype.card_coe,hS])
  have hmG : (∫ z, wilsonEndpointRelativeProfile eG G z) = b := by
    have h := wilsonEndpointRelativeMass_eq_global eG G hG hGS
    rw [one_pow,one_smul] at h
    exact h.trans (by
      dsimp only [G,b]
      rw [integral_physicalBinaryDaughter_eq_arityFullMass,Fintype.card_coe,thirdBinaryComplement_card_one q S hS])
  have hFsub : endpointAnchoredNorm r 8 (F-F₀) = wilsonProjectedEndpointNorm eF r 8 t F := by
    have h := taggedWilsonCovarianceDiagonal4_sub_projected eF (r := r) ht 8 F hF hFS
    simpa only [hmF,taggedWilsonCovarianceDiagonal4_eq_full,F₀,Pi.sub_apply] using h
  have hGsub : endpointAnchoredNorm r 8 (G-G₀) = wilsonProjectedEndpointNorm eG r 8 t G := by
    have h := taggedWilsonCovarianceDiagonal4_sub_projected eG (r := r) ht 8 G hG hGS
    simpa only [hmG,taggedWilsonCovarianceDiagonal4_eq_full,G₀,Pi.sub_apply] using h
  let R (z : WilsonBlockExterior S.1 ⊕ WilsonBlockExterior (hierarchyRemaining q \ S.1) → UnitTorus) :=
    endpointBinarySource F G H z-endpointBinarySource F₀ G₀ H z
  have hR : Measurable R :=
    (endpointBinarySource_measurable F G H hF.measurable hG.measurable hH.measurable).sub
      (endpointBinarySource_measurable F₀ G₀ H hF₀.measurable hG₀.measurable hH.measurable)
  have hRS (a : UnitTorus) (z : WilsonBlockExterior S.1 ⊕
      WilsonBlockExterior (hierarchyRemaining q \ S.1) → UnitTorus) : R (fun j ↦ a+z j) = R z := by
    unfold R
    rw [endpointBinarySource_stationary F G H hFS hGS,endpointBinarySource_stationary F₀ G₀ H hF₀S hG₀S]
  have hEq : endpointAnchoredNorm r 8 (fun z ↦ R (z ∘ e)) = endpointAnchoredNorm r 8 R :=
    endpointAnchoredNorm_reindex (q,false) e.symm r 8 R hR hRS
  have hKernel : ENNReal.ofReal (r⁻¹^2) *
      (∫⁻ d : UnitTorus,compactTorusHeatWeight 1 r 8 d*‖H d‖ₑ) ≤ ENNReal.ofReal C := by
    refine (mul_le_mul_left' (hConn hm hr hr₁).2 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
  have h := taggedThirdBinary22_endpoint_correction_norm (none : WilsonBlockExterior S.1) hr 8 H hH
    F F₀ G G₀ hF hF₀ hG hG₀ hFS hF₀S hGS hG₀S (ENNReal.ofReal C) hKernel
  change aritySpatialScale r 3 * endpointAnchoredNorm r 8 (fun z ↦ R (z ∘ e)) ≤ _
  rw [hEq,← hFsub,← hGsub]
  exact h

end FixedMass
