import FixedMass.RareRescaledLowFrequency
import FixedMass.RareRoughPolyChart
import FixedMass.PhysicalHeatKernelForm
import FixedMass.RareHeatPolynomials
import FixedMass.RareSpatialDilation

/-! The rescaled and zero-extended effective operator has exactly the
kernel whose pointwise limit is used in the rare rough profiles. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareCenteredPotentialKernelUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem rareTransport_smoothedPotential_integral_kernel (L : ℝ) [Fact (0 < L)]
    {t : ℝ} (ht : 0 < t) (V : UnitTorusOperator) (f : PhysicalTorusL2 L) :
    let S := torusFourierHeat t ht.le
    let D := rareTorusDilation L
    ⇑(((L^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator L (S*V*S) f) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x ↦ ∫ y, ((L⁻¹^6 : ℝ):ℂ)*physicalHeatSmoothedKernel ht V (D x,D y)*f y := by
  intro S D
  let J := rareTorusRescaling L
  let u := J.symm f
  let A := S*V*S
  let h := J (A u)
  have hf : J u = f := J.apply_symm_apply f
  have hL : 0 < L := Fact.out
  let c : ℂ := ((L⁻¹^2:ℝ):ℂ)
  let c₆ : ℂ := ((L⁻¹^6:ℝ):ℂ)
  let d : ℂ := ((L^2:ℝ)⁻¹:ℂ)
  let μ : Measure (PAMTorus L) := volume
  let ν : Measure UnitTorus := volume
  have hD := rareTorusDilation_measurePreserving L
  have hOut : rareTransportOperator L A f = h := by rw [← hf,rareTransportOperator_apply]
  have hScale : ⇑f =ᵐ[μ] fun y ↦ c*u (D y) := hf ▸ rareTorusRescaling_coe L u
  have hK := physicalHeatSmoothedKernel_is_integral_kernel ht V u
  have hDK : Measure.QuasiMeasurePreserving D μ ν := by
    refine ⟨hD.measurable,?_⟩
    rw [hD.map_eq]
    exact Measure.smul_absolutelyContinuous
  have hTr : ⇑h =ᵐ[μ] fun x ↦ c*A u (D x) := rareTorusRescaling_coe L (A u)
  have hS : ⇑(d • h) =ᵐ[μ] fun x ↦ d*h x := by
    simpa only [Pi.smul_apply,smul_eq_mul] using Lp.coeFn_smul d h
  change ⇑(d • rareTransportOperator L A f) =ᵐ[μ]
    fun x ↦ ∫ y,c₆*physicalHeatSmoothedKernel ht V (D x,D y)*f y
  rw [hOut]
  filter_upwards [hS,hTr,hDK.ae hK] with x hx hx' hk
  change (∫ y,physicalHeatSmoothedKernel ht V (D x,y)*u y ∂ν) = A u (D x) at hk
  rw [hx,hx',← hk]
  let g (y : UnitTorus) := physicalHeatSmoothedKernel ht V (D x,y)*u y
  have hg : Measurable g :=
    (((continuous_physicalHeatSmoothedKernel ht V).measurable.comp
      (measurable_const.prodMk measurable_id))).mul (Lp.stronglyMeasurable u).measurable
  have hI : (∫ y,g (D y) ∂μ) = ((L^4:ℝ):ℂ)*(∫ y,g y ∂ν) := by
    have hMap := integral_map hD.measurable.aemeasurable
      (hg.aestronglyMeasurable (μ := Measure.map (rareTorusDilation L) μ))
    change (∫ y,g y ∂Measure.map (rareTorusDilation L) μ) =
      ∫ y,g (D y) ∂μ at hMap
    rw [← hMap]
    rw [show Measure.map (rareTorusDilation L) μ = ENNReal.ofReal (L^4) • ν from hD.map_eq]
    change (∫ y,g y ∂(ENNReal.ofReal (L^4) • ν)) = _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hL.le _),Complex.real_smul]
  have he : (∫ y,c₆*physicalHeatSmoothedKernel ht V (D x,D y)*f y ∂μ) =
      (c₆*c)*(∫ y,g (D y) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hScale] with y hy
    rw [hy]
    dsimp only [g]
    ring
  change d*(c*∫ y,g y ∂ν) = _
  rw [he,hI]
  dsimp only [c,c₆,d]
  push_cast
  field_simp [show (L:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hL.ne']
  <;> ring

def rareCenteredSmoothedPotentialKernel (L m α τ : ℝ) [Fact (0 < L)]
    (hm : 0 < m) (hα : 0 < α) (hτ : 0 < τ) (U : UnitTorusOperator)
    (z : Coordinates 4 × Coordinates 4) : ℂ := by
  classical
  let E := centeredFundamentalCell4 L
  let X (x : Coordinates 4) := rareRoughCellProjection L⁻¹ 0 x
  let V := effectivePotential (cutoffGreen m τ hm hτ) U
  exact if z.1 ∈ E ∧ z.2 ∈ E then
    ((L⁻¹^6:ℝ):ℂ)*physicalHeatSmoothedKernel (mul_pos hα hτ) V (X z.1,X z.2) else 0

set_option maxHeartbeats 4300000 in
theorem rareCenteredSmoothedPotential_apply_kernel (L : ℝ) [Fact (0 < L)]
    {m α τ : ℝ} (hm : 0 < m) (hα : 0 < α) (hτ : 0 < τ)
    (U : UnitTorusOperator) (f : EuclideanRealL2) :
    ⇑(rareCenteredRealize (rareScaledSmoothedPotential L m α τ hm hα.le hτ U) f) =ᵐ[volume]
      (fun x ↦ (∫ y,rareCenteredSmoothedPotentialKernel L m α τ hm hα hτ U (x,y)*(f y:ℂ)).re) := by
  let C := centeredFundamentalCell4 L
  let I := centeredTorusL2Embedding L
  let J := rareCenteredTorusRestriction L f
  let μ : Measure (PAMTorus L) := volume
  let g := Complex.ofRealCLM.compLpL 2 μ J
  let D := rareTorusDilation L
  let P := torusProjection4 L
  let V := effectivePotential (cutoffGreen m τ hm hτ) U
  let ht := mul_pos hα hτ
  let T := rareScaledSmoothedPotential L m α τ hm hα.le hτ U
  let a := Complex.reCLM.compLpL 2 μ (T g)
  let q (x : Coordinates 4) := (∫ y,rareCenteredSmoothedPotentialKernel L m α τ hm hα hτ U (x,y)*(f y:ℂ)).re
  have hC : MeasurableSet C := centeredFundamentalCell4_measurable L
  have hEq : rareCenteredRealize T f = I a := by
    change I (rareRealOperator T (I.toContinuousLinearMap.adjoint f)) = I a
    rw [← rareCenteredTorusRestriction_eq_adjoint]
    rfl
  rw [hEq]
  refine (centeredTorusL2Embedding_coe L a).trans ?_
  have hP := torusProjection4_centered_measurePreserving L
  have hg : ⇑g =ᵐ[μ] fun y ↦ (J y:ℂ) := Complex.ofRealCLM.coeFn_compLpL J
  have ha : ⇑a =ᵐ[μ] fun x ↦ (T g x).re := Complex.reCLM.coeFn_compLpL (T g)
  have hT := rareTransport_smoothedPotential_integral_kernel L ht V g
  have hT' : ⇑(T g) =ᵐ[μ] fun x ↦
      ∫ y,((L⁻¹^6 : ℝ):ℂ)*physicalHeatSmoothedKernel ht V (D x,D y)*g y := by
    unfold T rareScaledSmoothedPotential
    rw [terminalSmoothing_eq_torusFourierHeat]
    exact hT
  have hDproj (x : Coordinates 4) : D (P x) = rareRoughCellProjection L⁻¹ 0 x := by
    rw [rareRoughCellProjection,zero_add]
    exact rareTorusDilation_projection L x
  have hOn : (fun x ↦ a (P x)) =ᵐ[(volume : Measure (Coordinates 4)).restrict C] q := by
    filter_upwards [hP.quasiMeasurePreserving.ae ha,hP.quasiMeasurePreserving.ae hT',ae_restrict_mem hC]
      with x ha' hTx hx
    change a (P x) = q x
    rw [ha',hTx]
    let k (y : PAMTorus L) := ((L⁻¹^6:ℝ):ℂ)*physicalHeatSmoothedKernel ht V (D (P x),D y)*g y
    have hk : Measurable k := by
      dsimp only [k]
      exact ((continuous_physicalHeatSmoothedKernel ht V).measurable.comp
        (measurable_const.prodMk (continuous_rareTorusDilation L).measurable) |>.const_mul _).mul
          (Lp.stronglyMeasurable g).measurable
    have hm := integral_map hP.measurable.aemeasurable (hk.aestronglyMeasurable
      (μ := Measure.map P (volume.restrict C)))
    rw [hP.map_eq] at hm
    change (∫ y,k y).re = _
    rw [hm,← integral_indicator hC]
    apply congrArg Complex.re
    apply integral_congr_ae
    have hJ := hP.quasiMeasurePreserving.ae (rareCenteredTorusRestriction_coe L f)
    have hG := hP.quasiMeasurePreserving.ae hg
    have hInside : ∀ᵐ y ∂((volume : Measure (Coordinates 4)).restrict C), g (P y) = (f y:ℂ) := by
      filter_upwards [hJ,hG,ae_restrict_mem hC] with y hy hgy hyC
      change J (P y) = f (rareCenteredRepresentative L (P y)) at hy
      rw [hgy,hy,rareCenteredRepresentative_projection L hyC]
    have hInside' : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∈ C → g (P y) = (f y:ℂ) :=
      (ae_restrict_iff' hC).mp hInside
    filter_upwards [hInside'] with y hy
    by_cases hyC : y ∈ C
    · rw [indicator_of_mem hyC]
      unfold rareCenteredSmoothedPotentialKernel
      rw [if_pos ⟨hx,hyC⟩]
      change k (P y) = _
      rw [show k (P y) = ((L⁻¹^6:ℝ):ℂ)*physicalHeatSmoothedKernel ht V (D (P x),D (P y))*g (P y) from rfl,
        hy hyC,hDproj,hDproj]
    · rw [indicator_of_not_mem hyC]
      unfold rareCenteredSmoothedPotentialKernel
      rw [if_neg (fun h ↦ hyC h.2),zero_mul]
  have hInd := (ae_eq_restrict_iff_indicator_ae_eq hC).mp hOn
  refine hInd.trans (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx]
  · rw [indicator_of_not_mem hx]
    change 0 = (∫ y,rareCenteredSmoothedPotentialKernel L m α τ hm hα hτ U (x,y)*(f y:ℂ)).re
    simp [rareCenteredSmoothedPotentialKernel,show x ∉ centeredFundamentalCell4 L from hx]

end FixedMass
