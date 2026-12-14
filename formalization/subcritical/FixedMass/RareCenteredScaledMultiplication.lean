import FixedMass.RareRayleighLimitPairings
import FixedMass.RareSpatialDilation

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareCenteredMultiplicationUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem rareCenteredScaledMultiplication_coe (L : ℝ) [Fact (0 < L)]
    (c : ℝ) (A : UnitTorusOperator) (a : UnitTorus → ℝ)
    (hA : ∀ f : UnitTorusL2,
      ⇑(A f) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ (a x:ℂ)*f x)
    (f : EuclideanRealL2) (hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → f x = 0) :
    ⇑(rareCenteredRealize (((c:ℂ) • rareTransportOperator L A) : PhysicalTorusOperator L) f) =ᵐ[volume]
      (fun x ↦ (c*a (torusProjection4 1 (L⁻¹ • x)))*f x) := by
  let μ : Measure (PAMTorus L) := volume
  let D := rareTorusDilation L
  let P := torusProjection4 L
  let C := centeredFundamentalCell4 L
  let E := centeredTorusL2Embedding L
  let R := rareCenteredTorusRestriction L f
  let S := rareTorusRescaling L
  let g := rareTorusComplexify L R
  let v := S.symm g
  let Q : PhysicalTorusOperator L := (c:ℂ) • rareTransportOperator L A
  let w := Complex.reCLM.compLpL 2 μ (Q g)
  have hv : S v = g := S.apply_symm_apply _
  have hQ : ⇑(Q g) =ᵐ[μ] (fun x ↦ (c:ℂ)*((a (D x):ℂ)*g x)) := by
    have hh := rareTransportOperator_coe_of_multiplication L A (fun x ↦ (a x:ℂ)) v (hA v)
    rw [hv] at hh
    have hq := Lp.coeFn_smul (c:ℂ) (rareTransportOperator L A g)
    filter_upwards [hh,hq] with x hx hq'
    change ((c:ℂ) • rareTransportOperator L A g) x = _
    rw [hq',Pi.smul_apply,smul_eq_mul,hx]
  have hg : ⇑g =ᵐ[μ] fun x ↦ (R x:ℂ) := Complex.ofRealCLM.coeFn_compLpL R
  have hw : ⇑w =ᵐ[μ] fun x ↦ (c*a (D x))*R x := by
    filter_upwards [hQ,hg,Complex.reCLM.coeFn_compLpL (Q g)] with x hx hg' hw'
    change w x = _
    rw [hw',hx,hg']
    change (((c:ℂ)*((a (D x):ℂ)*(R x:ℂ))).re) = (c*a (D x))*R x
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,mul_assoc]
  have hEq : rareCenteredRealize Q f = E w := by
    change E (rareRealOperator Q (E.toContinuousLinearMap.adjoint f)) = E w
    rw [← rareCenteredTorusRestriction_eq_adjoint]
    rfl
  change ⇑(rareCenteredRealize Q f) =ᵐ[volume] _
  rw [hEq]
  refine (centeredTorusL2Embedding_coe L w).trans ?_
  have hP := torusProjection4_centered_measurePreserving L
  have hC : MeasurableSet C := centeredFundamentalCell4_measurable L
  have hOn : (fun x ↦ w (P x)) =ᵐ[(volume : Measure (Coordinates 4)).restrict C]
      (fun x ↦ (c*a (torusProjection4 1 (L⁻¹ • x)))*f x) := by
    filter_upwards [hP.quasiMeasurePreserving.ae hw,hP.quasiMeasurePreserving.ae (rareCenteredTorusRestriction_coe L f),
      ae_restrict_mem hC] with x hx hRx hMem
    change w (P x) = (c*a (D (P x)))*R (P x) at hx
    change R (P x) = f (rareCenteredRepresentative L (P x)) at hRx
    rw [hx,hRx,rareCenteredRepresentative_projection L hMem]
    dsimp only [D,P]
    rw [rareTorusDilation_projection]
  refine ((ae_eq_restrict_iff_indicator_ae_eq hC).mp hOn).trans ?_
  filter_upwards [hf] with x hx
  by_cases h : x ∈ C
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h,hx h,mul_zero]

end FixedMass
