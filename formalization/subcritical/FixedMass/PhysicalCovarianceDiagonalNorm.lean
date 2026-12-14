import FixedMass.PhysicalMeanProfileOrder
import FixedMass.PhysicalThirdDiagonalChannel
import PAM4D.TaggedThirdAnchorSlice

/-! Invariance of the complete weighted covariance norm under the
physical attachment conventions, including diagonal subtraction. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalCovariance_diagonal_sub_anchoredNorm_eq {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t r M : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M) :
    let F := physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V)
    let b := physicalArityFullMass P ht V 2
    (∀ a x, F ((a+·) ∘ x) = F x) →
    endpointAnchoredNorm r 8 (fun x ↦ F x-b*wilsonFullHeatDiagonal t x) =
      ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder))) := by
  intro F b hS
  let e := coarseCovarianceOrder.symm
  let G := wilsonEndpointRelativeProfile e F
  let R := wilsonRelativeZeroMass t G
  have hF : Continuous F := continuous_physicalHeatCumulant_of_operator_bound P ht hM _
    (fun _ ↦ hV) (fun _ ↦ hB)
  have hG : Continuous G := wilsonEndpointRelativeProfile_continuous e hF
  have hR : Continuous R := wilsonRelativeZeroMass_continuous ht hG
  have hb : (∫ z,G z) = b := by
    have h := wilsonEndpointRelativeMass_eq_global e F hF hS
    simpa only [one_pow,one_smul,F,G,b,physicalArityFullMass] using h
  have h := taggedWilsonCovarianceDiagonal4_sub_projected e (r := r) ht 8 F hF hS
  change endpointAnchoredNorm r 8
    (fun x ↦ F x-taggedWilsonCovarianceDiagonal4 e t (∫ z,G z) x) =
      endpointAnchoredNorm r 8 (wilsonRelativeLift R) at h
  rw [hb,taggedWilsonCovarianceDiagonal4_eq_full,endpointAnchoredNorm_relativeLift hr 8 hR.measurable hR] at h
  change _ = ENNReal.ofReal (ordinaryCumulantNorm 2 r R)
  simpa only [ordinaryCumulantNorm,scaledCumulantNorm,Nat.cast_ofNat,
    show (4-2*(2:ℤ)) = 0 by decide,zpow_zero,one_mul,uvWeightedL1] using h

set_option maxHeartbeats 1300000 in
theorem physicalBinaryDaughter_two_sub_diagonal_norm {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    (P : Measure Ω) [IsFiniteMeasure P] {t r M : ℝ} (ht : 0 < t) (hr : 0 < r) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (hB : ∀ ω, ‖V ω‖ ≤ M) (o : Bool) (hCard : Fintype.card J = 1) :
    let C := physicalHeatCumulant P ht (fun _ : Fin 2 ↦ V)
    let F := physicalBinaryDaughter (J := J) P ht V o
    let b := physicalArityFullMass P ht V 2
    (∀ a x, C ((a+·) ∘ x) = C x) →
    endpointAnchoredNorm r 8 (fun x ↦ F x-b*wilsonFullHeatDiagonal t x) =
      ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder))) := by
  intro C F b hS
  let U := Option (Option (J × Bool))
  let D := binaryDaughterEndpointEquiv (J := J) o
  let e : Option J ≃ Fin 2 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_option,hCard]))
  let E := (e.prodCongr (Equiv.refl Bool)).symm.trans D
  have hF (x : U → UnitTorus) : F x = C (x ∘ E) := by
    change physicalHeatCumulant P ht (fun _ : Option J ↦ V) (x ∘ D) = C (x ∘ E)
    have hh := physicalHeatCumulant_slot_reindex P ht V e (x ∘ E)
    have hX : (x ∘ E) ∘ e.prodCongr (Equiv.refl Bool) = x ∘ D := by
      funext j
      simp only [E,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    rwa [hX] at hh
  have hD (x : U → UnitTorus) : wilsonFullHeatDiagonal t (x ∘ E) = wilsonFullHeatDiagonal t x := by
    unfold wilsonFullHeatDiagonal
    congr 1
    funext a
    exact E.prod_comp (fun j ↦ (compactTorusHeat4 1 t (x j-a) : ℂ))
  let R (x : Fin 2 × Bool → UnitTorus) := C x-b*wilsonFullHeatDiagonal t x
  have hR : Measurable R := (measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)).sub
    ((wilsonFullHeatDiagonal_continuous ht).measurable.const_mul b)
  have hRS (a : UnitTorus) (x : Fin 2 × Bool → UnitTorus) : R ((a+·) ∘ x) = R x := by
    unfold R
    rw [hS]
    exact congrArg (fun w ↦ C x-b*w) (wilsonFullHeatDiagonal_stationary t a x)
  have hEq : (fun x ↦ F x-b*wilsonFullHeatDiagonal t x) = fun x ↦ R (x ∘ E) := by
    funext x
    rw [hF,← hD x]
  have hReindex : endpointAnchoredNorm r 8 (fun x ↦ R (x ∘ E)) = endpointAnchoredNorm r 8 R := by
    simpa only [Equiv.symm_symm] using endpointAnchoredNorm_reindex (none : U) E.symm r 8 R hR hRS
  rw [hEq,hReindex]
  exact physicalCovariance_diagonal_sub_anchoredNorm_eq P ht hr hM V hV hB hS

end FixedMass
