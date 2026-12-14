import FixedMass.RareMarkedRealTransport
import FixedMass.RareRayleighLimitPairings

/-! The exact marked Gram identity in the Euclidean centered space. -/

open Filter Function MeasureTheory PAM4D
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rare_marked_centered_inner {Ω : Type*} [MeasurableSpace Ω]
    (L : ℝ) [Fact (0 < L)] {m α τ : ℝ} (hm : 0 < m) (hα : 0 < α) (hτ : 0 < τ)
    (U : ScreeningPotentialSection Ω) (sample : Ω)
    (hInv : IsUnit (1 - U.operator sample*cutoffGreen m τ hm hτ)) (u v : EuclideanRealL2) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα.le hτ
    let W := (1+K*effectivePotential K (U.operator sample))*S
    let J := S*effectiveMarked K (U.operator sample)*S
    let W' := rareCenteredRealize (rareTransportOperator L W)
    let J' := rareCenteredRealize (rareTransportOperator L J)
    ⟪W' u,W' v⟫_ℝ = ⟪u,J' v⟫_ℝ := by
  intro K S W J W' J'
  let e := centeredTorusL2Embedding L
  let P := e.toContinuousLinearMap.adjoint
  let C := rareTorusComplexify L
  let Wₗ := rareTransportOperator L W
  let Jₗ := rareTransportOperator L J
  let R := rareRealOperator Wₗ
  have hW (f : UnitTorusL2) : unitTorusL2Conjugation (W f) = W (unitTorusL2Conjugation f) :=
    physical_marked_conjugation_commutes hm hα hτ U sample hInv f
  have hC (f : TorusRealL2 L) : C (R f) = Wₗ (C f) := rareTransportOperator_real_apply L W hW f
  have hPu : C (P u) = rareCenteredComplexRestriction L u := by
    change rareTorusComplexify L (_ : TorusRealL2 L) = rareTorusComplexify L _
    rw [rareCenteredTorusRestriction_eq_adjoint]
  have hPv : C (P v) = rareCenteredComplexRestriction L v := by
    change rareTorusComplexify L (_ : TorusRealL2 L) = rareTorusComplexify L _
    rw [rareCenteredTorusRestriction_eq_adjoint]
  rw [rareCenteredRealize_inner_eq_restriction Jₗ u v]
  change ⟪e (R (P u)),e (R (P v))⟫_ℝ =
    (⟪rareCenteredComplexRestriction L u,Jₗ (rareCenteredComplexRestriction L v)⟫_ℂ).re
  rw [e.inner_map_map,rareRealOperator_inner_eq_re]
  change (⟪C (R (P u)),Wₗ (C (P v))⟫_ℂ).re = _
  rw [hC,hPu,hPv]
  obtain ⟨a,ha⟩ := (rareTorusRescaling L).surjective (rareCenteredComplexRestriction L u)
  obtain ⟨b,hb⟩ := (rareTorusRescaling L).surjective (rareCenteredComplexRestriction L v)
  rw [← ha,← hb]
  change (⟪rareTransportOperator L W (rareTorusRescaling L a),
      rareTransportOperator L W (rareTorusRescaling L b)⟫_ℂ).re =
    (⟪rareTorusRescaling L a,rareTransportOperator L J (rareTorusRescaling L b)⟫_ℂ).re
  rw [rareTransportOperator_apply,rareTransportOperator_apply,rareTransportOperator_apply,
    (rareTorusRescaling L).inner_map_map,(rareTorusRescaling L).inner_map_map]
  exact congrArg Complex.re (rareMarkedTest_inner hα.le hm hτ hInv (U.operator_inner_symmetric sample) a b)

end FixedMass
