import PaperAlignment.AnchorProjection

/-! Continuity of the heat-tested projection including its second-order part. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open private mul_exp_neg_mul_le_inv physicalHeatVector_half from FixedMass.PhysicalHeatDomainApproximation
variable {t : ℝ} (ht : 0 < t)

theorem heat_laplacian :
    Continuous (fun x : UnitTorus => bareDomainOperator 0 (physicalHeatDomain ht x)) := by
  let s := t/2
  have hs : 0 < s := half_pos ht
  let c (k : Grid 4) := (frequency k : ℂ) * torusHeatSymbol 1 s k
  have hc (k : Grid 4) : ‖c k‖ ≤ 1/s := by
    have hq : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [c,torusHeatSymbol]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hq,Complex.norm_exp,
      Complex.neg_re,Complex.ofReal_re]
    exact mul_exp_neg_mul_le_inv (q:=frequency k) hs
  let L : UnitTorusOperator := torusFourierMultiplier c (by positivity) hc
  have he (x : UnitTorus) : bareDomainOperator 0 (physicalHeatDomain ht x) =
      L (physicalHeatVector hs x) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [bareDomainOperator_repr,massiveFrequency,zero_add]
    change (frequency k : ℂ) * (torusOperatorFourierBasis 1).repr (physicalHeatVector ht x) k = _
    rw [← physicalHeatVector_half ht x,torusFourierHeat_repr]
    simp only [L,torusFourierMultiplier_repr,c,mul_assoc]
    rfl
  simp_rw [he]
  exact L.continuous.comp (continuous_physicalHeatVector hs)

theorem projected_continuous (f : Grid 4 → ℝ) :
    Continuous (projectedKernel ht f) := by
  have hc : Continuous (fun x => projection f (physicalHeatDomain ht x)) :=
    (continuous_const.smul (continuous_physicalHeatVector ht)).sub
      (continuous_const.smul (heat_laplacian ht))
  exact ((continuous_physicalHeatVector ht).comp continuous_fst).inner (hc.comp continuous_snd)

theorem remainder_continuous (f : Grid 4 → ℝ) {E : Ends → ℂ} (h : Continuous E) :
    Continuous (remainder ht f E) :=
  (h.sub (projected_continuous ht f)).comp
    (continuous_const.prodMk (continuous_apply (0:Fin 1)))

end Critical.Tangent.Anchored
end
