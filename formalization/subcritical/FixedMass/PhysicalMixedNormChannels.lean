import FixedMass.PhysicalMarkedMeanUpwardNorm
import PAM4D.TaggedProjectedIntegrability

/-! Weighted estimates of the marked upward and binary channels
in the anchored relative coordinates used for the physical flow. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_markedUpwardChannel_relative_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} [Fintype I] (i : I) (k n m₁ : ℕ) {m r : ℝ},
      0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 →
      ∀ (F : (Option (Option I) → UnitTorus) → ℂ), Continuous F →
      (∀ a z, F (fun j => a+z j) = F z) →
      ∀ (e : I ≃ Fin (n+1)) (e' : Option (Option I) ≃ Fin (m₁+1)),
      let H := physicalResidualConnector m α (r^2)
      let P (z : Fin n → UnitTorus) := endpointUpwardSource F H (Fin.cons 0 z ∘ e)
      let Q (z : Fin m₁ → UnitTorus) := F (Fin.cons 0 z ∘ e')
      scaledCumulantNorm (2-2*(k:ℤ)) r P ≤ C*scaledCumulantNorm (2-2*((k+1:ℕ):ℤ)) r Q := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_marked_upward hα.le hα' 8
  refine ⟨C,hC,?_⟩
  intro I _ i k n m₁ m r hm hr hr₁ F hF hFS e e' H P Q
  have hθ : 0 < smoothingResidualTime α (r^2) := smoothingResidualTime_pos (by linarith) (sq_pos_of_pos hr)
  have hH : Continuous H := continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  have hS := endpointUpwardSource_continuous4 F H hF hH
  have hLe := h i k hm hr hr₁ F hF.measurable hFS
  change markedAritySpatialScale r k*endpointAnchoredNorm r 8 (endpointUpwardSource F H) ≤
    ENNReal.ofReal C*(markedAritySpatialScale r (k+1)*endpointAnchoredNorm r 8 F) at hLe
  rw [endpointMarkedNorm_eq_scaledCumulantNorm hr k (endpointUpwardSource F H) e hS
    (endpointUpwardSource_stationary F H hFS),
    endpointMarkedNorm_eq_scaledCumulantNorm hr (k+1) F e' hF hFS,
    ← ENNReal.ofReal_mul hC] at hLe
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (scaledCumulantNorm_nonneg hr _ _))).1 hLe

set_option maxHeartbeats 1700000 in
theorem exists_markedBinaryChannel_relative_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I J : Type} [Fintype I] [Fintype J] (i : I)
      {k a b : ℕ} (hab : a+b=k+1) (n : ℕ) {m r : ℝ},
      0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 →
      ∀ (F : (Option I → UnitTorus) → ℂ) (G : (Option J → UnitTorus) → ℂ),
      Continuous F → Continuous G →
      (∀ u z, F (fun j => u+z j) = F z) → (∀ u z, G (fun j => u+z j) = G z) →
      ∀ (e : I ⊕ J ≃ Fin (n+1)) (leftMarked : Bool),
      let H := physicalResidualConnector m α (r^2)
      let P (z : Fin n → UnitTorus) := endpointBinarySource F G H (Fin.cons 0 z ∘ e)
      let aScale := if leftMarked then markedAritySpatialScale r a else aritySpatialScale r a
      let bScale := if leftMarked then aritySpatialScale r b else markedAritySpatialScale r b
      ENNReal.ofReal (scaledCumulantNorm (2-2*(k:ℤ)) r P) ≤
        ENNReal.ofReal C*(aScale*endpointAnchoredNorm r 8 F)*(bScale*endpointAnchoredNorm r 8 G) := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_marked_binary hα.le hα' 8
  refine ⟨C,hC,?_⟩
  intro I J _ _ i k a b hab n m r hm hr hr₁ F G hF hG hFS hGS e leftMarked H P aScale bScale
  have hθ : 0 < smoothingResidualTime α (r^2) := smoothingResidualTime_pos (by linarith) (sq_pos_of_pos hr)
  have hH : Continuous H := continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  have hI (x : I → UnitTorus) (y : J → UnitTorus) :
      Integrable (fun z : UnitTorus × UnitTorus => F (unoptionEndpoints (x,z.1))*H (z.1-z.2)*G (unoptionEndpoints (y,z.2))) := by
    have hX : Continuous (fun z : UnitTorus × UnitTorus => unoptionEndpoints (x,z.1)) :=
      continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_fst)
    have hY : Continuous (fun z : UnitTorus × UnitTorus => unoptionEndpoints (y,z.2)) :=
      continuous_unoptionEndpoints.comp (continuous_const.prodMk continuous_snd)
    exact (((hF.comp hX).mul (hH.comp (continuous_fst.sub continuous_snd))).mul
      (hG.comp hY)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLe := h i hab hm hr hr₁ F G hF.measurable hG.measurable hFS hGS hI leftMarked
  change markedAritySpatialScale r k*endpointAnchoredNorm r 8 (endpointBinarySource F G H) ≤
    ENNReal.ofReal C*(aScale*endpointAnchoredNorm r 8 F)*(bScale*endpointAnchoredNorm r 8 G) at hLe
  rw [endpointMarkedNorm_eq_scaledCumulantNorm hr k (endpointBinarySource F G H) e
    (endpointBinarySource_continuous4 F G H hF hG hH)
    (endpointBinarySource_stationary F G H hFS hGS)] at hLe
  exact hLe

end FixedMass
