import FixedMass.PhysicalMarkedMeanUpwardNorm
import PAM4D.TaggedThirdBinaryCorrection

/-! Weighted cost of replacing the marked mean and ordinary covariance
by their respective diagonals in a literal marked binary source. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem markedTwoSlot_spatialScale_eq_third {r : ℝ} (hr : 0 < r) :
    markedAritySpatialScale r 2 = aritySpatialScale r 3 := by
  rw [markedAritySpatialScale_eq hr,aritySpatialScale]
  norm_num only [Nat.cast_ofNat,show (2-2*(2:ℤ))=(-2:ℤ) by decide,
    show (4-2*(3:ℝ))=(-2:ℝ) by norm_num]
  rw [← Real.rpow_intCast]
  norm_num

set_option maxHeartbeats 1300000 in
theorem exists_markedTwoSlot_binaryReplacement_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I J : Type} [Fintype I] [Fintype J] (i : I) {m r : ℝ},
      0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 →
      ∀ (F F₀ : (Option I → UnitTorus) → ℂ) (G G₀ : (Option J → UnitTorus) → ℂ),
      Continuous F → Continuous F₀ → Continuous G → Continuous G₀ →
      (∀ a z, F (fun j => a+z j) = F z) → (∀ a z, F₀ (fun j => a+z j) = F₀ z) →
      (∀ a z, G (fun j => a+z j) = G z) → (∀ a z, G₀ (fun j => a+z j) = G₀ z) →
      ∀ (e : I ⊕ J ≃ Fin 4),
      let H := physicalResidualConnector m α (r^2)
      let D (z : I ⊕ J → UnitTorus) := endpointBinarySource F G H z-endpointBinarySource F₀ G₀ H z
      ENNReal.ofReal (scaledCumulantNorm (-2) r (fun z => D (Fin.cons 0 z ∘ e))) ≤
        ENNReal.ofReal C*(endpointAnchoredNorm r 8 F*endpointAnchoredNorm r 8 (G-G₀)+
          endpointAnchoredNorm r 8 (F-F₀)*endpointAnchoredNorm r 8 G₀) := by
  obtain ⟨C,hC,hConn⟩ := exists_physicalResidualConnector_bound hα.le hα' 8
  refine ⟨C,hC,?_⟩
  intro I J _ _ i m r hm hr hr₁ F F₀ G G₀ hF hF₀ hG hG₀ hFS hF₀S hGS hG₀S e H D
  have hθ : 0 < smoothingResidualTime α (r^2) := smoothingResidualTime_pos (by linarith) (sq_pos_of_pos hr)
  have hH : Continuous H := continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  have hD : Continuous D := (endpointBinarySource_continuous4 F G H hF hG hH).sub
    (endpointBinarySource_continuous4 F₀ G₀ H hF₀ hG₀ hH)
  have hDS (a : UnitTorus) (z : I ⊕ J → UnitTorus) : D (fun j => a+z j) = D z := by
    dsimp only [D]
    rw [endpointBinarySource_stationary F G H hFS hGS,endpointBinarySource_stationary F₀ G₀ H hF₀S hG₀S]
  have hNorm := endpointMarkedNorm_eq_scaledCumulantNorm hr 2 D e hD hDS
  change markedAritySpatialScale r 2*endpointAnchoredNorm r 8 D =
    ENNReal.ofReal (scaledCumulantNorm (-2) r (fun z => D (Fin.cons 0 z ∘ e))) at hNorm
  rw [markedTwoSlot_spatialScale_eq_third hr] at hNorm
  rw [← hNorm]
  have hKernel : ENNReal.ofReal (r⁻¹^2) *
      (∫⁻ d : UnitTorus,compactTorusHeatWeight 1 r 8 d*‖H d‖ₑ) ≤ ENNReal.ofReal C := by
    refine (mul_le_mul_left' (hConn hm hr hr₁).2 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
  exact taggedThirdBinary22_endpoint_correction_norm i hr 8 H hH F F₀ G G₀ hF hF₀ hG hG₀
    hFS hF₀S hGS hG₀S (ENNReal.ofReal C) hKernel

end FixedMass
