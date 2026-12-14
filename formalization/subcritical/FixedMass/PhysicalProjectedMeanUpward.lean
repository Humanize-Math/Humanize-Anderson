import FixedMass.PhysicalMeanUpwardIdentity
import PAM4D.TaggedThirdAnchorSlice
import PAM4D.WilsonProjectedUpward

/-! The projected mean source from the covariance remainder at its
actual input radius. The covariance mass has no contribution. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalProjectedMeanUpward_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} [Fintype I] {m r : ℝ}, 0 ≤ m → 0 < r → r ≤ 1 →
      ∀ (e : Fin 2 ≃ I) (e' : Fin 4 ≃ Option (Option I))
        (F : (Option (Option I) → UnitTorus) → ℂ),
        Continuous F → (∀ a x, F (fun j ↦ a+x j) = F x) →
        ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2) (wilsonEndpointRelativeProfile e
          (endpointUpwardSource F (physicalResidualConnector m α (r^2))))) ≤
        C * ordinaryCumulantNorm 2 r (removeCumulantDiagonal (α*r^2) (wilsonEndpointRelativeProfile e' F)) := by
  obtain ⟨A,hA,hUp⟩ := wilsonEndpointUpward_zeroMass_anchoredNorm_le 8 1 hα
  obtain ⟨B,hB,hConn⟩ := exists_physicalResidualConnector_bound hα.le hα' 8
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro I _ m r hm hr hr₁ e e' F hF hFS
  let t := α*r^2
  let K := physicalResidualConnector m α (r^2)
  let c := B*r⁻¹^2
  let H := wilsonRelativeZeroMass t (wilsonEndpointRelativeProfile e (endpointUpwardSource F K))
  let Z := wilsonRelativeZeroMass t (wilsonEndpointRelativeProfile e' F)
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  have hK : Measurable K := measurable_physicalResidualConnector _ _ _
  have hc : 0 ≤ c := mul_nonneg hB (sq_nonneg _)
  have hb (x : UnitTorus) : ‖K x‖ ≤ c := by
    rw [← ENNReal.ofReal_le_ofReal_iff hc,ofReal_norm_eq_enorm]
    exact (hConn hm hr hr₁).1 x
  have hH : Continuous H := wilsonRelativeZeroMass_continuous ht
    (wilsonEndpointRelativeProfile_continuous e (endpointUpwardSource_continuous F K hF hK hc hb))
  have hZ : Continuous Z := wilsonRelativeZeroMass_continuous ht
    (wilsonEndpointRelativeProfile_continuous e' hF)
  have h := hUp (I := I) (n := 1) (m := 3) le_rfl (L := 1) hr e e' F K hF hFS hK c hc hb
  change endpointAnchoredNorm r 8 (wilsonRelativeLift H) ≤
    (ENNReal.ofReal A * ENNReal.ofReal c)*endpointAnchoredNorm r 8 (wilsonRelativeLift Z) at h
  rw [endpointAnchoredNorm_relativeLift hr 8 hH.measurable hH,
    endpointAnchoredNorm_relativeLift hr 8 hZ.measurable hZ] at h
  rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (mul_nonneg hA hc)] at h
  have hNon (n : ℕ) (G : (Fin n → UnitTorus) → ℂ) :
      0 ≤ uvWeightedL1 volume (uvScaledExteriorWeight r 8) G := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 x)) (norm_nonneg _)
  have hR : uvWeightedL1 volume (uvScaledExteriorWeight r 8) H ≤
      A*c*uvWeightedL1 volume (uvScaledExteriorWeight r 8) Z :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hA hc) (hNon 3 Z))).mp h
  change ordinaryCumulantNorm 1 r H ≤ A*B*ordinaryCumulantNorm 2 r Z
  unfold ordinaryCumulantNorm scaledCumulantNorm
  norm_num only [Nat.cast_one,Nat.cast_ofNat,show (4-2*(1:ℤ)) = 2 by decide,
    show (4-2*(2:ℤ)) = 0 by decide,zpow_ofNat,zpow_zero,one_mul]
  refine (mul_le_mul_of_nonneg_left hR (sq_nonneg r)).trans_eq ?_
  dsimp only [c]
  rw [show r^2*(A*(B*r⁻¹^2)*uvWeightedL1 volume (uvScaledExteriorWeight r 8) Z) =
      (r*r⁻¹)^2*(A*B)*(uvWeightedL1 volume (uvScaledExteriorWeight r 8) Z) by ring,
    mul_inv_cancel₀ hr.ne']
  simp only [one_pow,one_mul]
  simp [uvWeightedL1]

end FixedMass
