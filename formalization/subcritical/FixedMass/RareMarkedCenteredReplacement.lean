import FixedMass.RareMarkedMovingAddedProduct
import FixedMass.RareMarkedRealTransport

/-! Identification of a periodic marked replacement with the centered
Euclidean moving-response replacement. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareCenteredRealize_sub_norm_of_support (L : ℝ) [Fact (0 < L)]
    (A : UnitTorusOperator)
    (hA : ∀ u, unitTorusL2Conjugation (A u) = A (unitTorusL2Conjugation u))
    (u v : EuclideanRealL2)
    (hSupp : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → u x = 0) :
    ‖u-rareCenteredRealize (rareTransportOperator L A) v‖ =
      ‖rareCenteredComplexRestriction L u-rareTransportOperator L A (rareCenteredComplexRestriction L v)‖ := by
  let E := centeredTorusL2Embedding L
  let C := rareTorusComplexify L
  let R := rareCenteredTorusRestriction L
  let W := rareTransportOperator L A
  let W' := rareRealOperator W
  have hU : E (R u) = u := centeredTorusL2Embedding_restriction_eq_of_support L u hSupp
  have hV : rareCenteredRealize W v = E (W' (R v)) := by
    change E (W' (E.toContinuousLinearMap.adjoint v)) = _
    rw [← rareCenteredTorusRestriction_eq_adjoint]
  have hW : C (W' (R v)) = W (C (R v)) := rareTransportOperator_real_apply L A hA (R v)
  conv_lhs =>
    rw [← hU,hV,← map_sub,E.norm_map,← rareTorusComplexify_norm,map_sub,hW]
  rfl

theorem RareRayleighScales.tendsto_rareCentered_marked_replacement
    (d : RareRayleighScales) (A : ℕ → ℕ → UnitTorusOperator)
    (hA : ∀ᶠ p in rareIteratedLimit, ∀ u, unitTorusL2Conjugation (A p.1 p.2 u) =
      A p.1 p.2 (unitTorusL2Conjugation u)) (u : ℕ → EuclideanRealL2) (v : EuclideanRealL2)
    (hSupp : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∉ centeredFundamentalCell4 (d.L n) → u n x = 0)
    (hPhysical : Tendsto (fun p : ℕ × ℕ => ‖d.restriction p.2 (u p.2)-
      @rareTransportOperator (d.L p.2) (d.hL₀ p.2) (A p.1 p.2) (d.restriction p.2 v)‖)
      rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ‖u p.2-@rareCenteredRealize (d.L p.2) (d.hL₀ p.2)
      (@rareTransportOperator (d.L p.2) (d.hL₀ p.2) (A p.1 p.2)) v‖) rareIteratedLimit (𝓝 0) := by
  have hSupp' : ∀ᶠ p : ℕ × ℕ in rareIteratedLimit, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∉ centeredFundamentalCell4 (d.L p.2) → u p.2 x = 0 :=
    Filter.eventually_curry_iff.2 (.of_forall fun _ => hSupp)
  refine hPhysical.congr' ?_
  filter_upwards [hA,hSupp'] with p ha hS
  letI : Fact (0 < d.L p.2) := d.hL₀ p.2
  exact (rareCenteredRealize_sub_norm_of_support (d.L p.2) (A p.1 p.2) ha (u p.2) v hS).symm

end FixedMass
