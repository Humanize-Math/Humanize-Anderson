import FixedMass.RareMarkedCutoffChart
import FixedMass.RareRayleighLimitPairings

/-! The Fourier domain and norm of a fixed compact smooth physical
probe on the growing centered charts. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareTorusMassive_repr (L m : ℝ) [Fact (0 < L)] (u : torusFreeDomain L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (rareTorusMassive L m u) k =
      (rareMassiveTorusFrequency L m k : ℂ)*(torusOperatorFourierBasis L).repr (u : PhysicalTorusL2 L) k := by
  change (torusOperatorFourierBasis L).repr
    (torusFreeGenerator L u + ((m : ℂ)-1) • (u : PhysicalTorusL2 L)) k = _
  simp only [map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    torusFreeGenerator_repr,rareMassiveTorusFrequency,Complex.ofReal_add]
  ring

theorem exists_rareUnitDomainOfRescaled (L m : ℝ) [Fact (0 < L)] (hm : 0 < m)
    (u : torusFreeDomain L) :
    ∃ v : UnitTorusDomain, rareTorusRescaling L (v : UnitTorusL2) = (u : PhysicalTorusL2 L) ∧
      rareTorusRescaling L (bareDomainOperator m v) = ((L^2 : ℝ) : ℂ) • rareTorusMassive L (m/L^2) u := by
  have hL : 0 < L := Fact.out
  let S := rareTorusRescaling L
  let F : UnitTorusL2 := S.symm (((L^2 : ℝ) : ℂ) • rareTorusMassive L (m/L^2) u)
  let hG := bareGreen_isDomainInverse m hm
  let v : UnitTorusDomain := ⟨bareGreen m hm F,hG.inDomain F⟩
  refine ⟨v,?_,?_⟩
  · apply (torusOperatorFourierBasis L).repr.injective
    ext k
    change (torusOperatorFourierBasis L).repr (rareTorusRescaling L (bareGreen m hm F)) k = _
    have hGreen : (torusOperatorFourierBasis 1).repr (bareGreen m hm F) k =
        ((massiveFrequency m k)⁻¹ : ℂ)*(torusOperatorFourierBasis 1).repr F k := by
      rw [bareGreen,torusFreeResolvent_repr]
      simp [torusFreeResolventSymbol,massiveFrequency]
    rw [rareTorusRescaling_repr,hGreen]
    have hF : (torusOperatorFourierBasis 1).repr F k =
        ((L^2 : ℝ) : ℂ)*(rareMassiveTorusFrequency L (m/L^2) k : ℂ)*
          (torusOperatorFourierBasis L).repr (u : PhysicalTorusL2 L) k := by
      rw [← rareTorusRescaling_repr L F]
      change (torusOperatorFourierBasis L).repr (S (S.symm _)) k = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,rareTorusMassive_repr,mul_assoc]
    rw [hF,rareMassiveTorusFrequency_scale,← mul_assoc,← mul_assoc,← Complex.ofReal_inv,
      ← Complex.ofReal_mul,← Complex.ofReal_mul]
    have hfm : massiveFrequency m k ≠ 0 := (massiveFrequency_pos hm k).ne'
    rw [show (massiveFrequency m k)⁻¹*L^2*(massiveFrequency m k/L^2)=1 by
      field_simp [hL.ne',hfm],Complex.ofReal_one,one_mul]
  · have h := hG.apply_inverse F
    change bareDomainOperator m v = F at h
    rw [h]
    exact S.apply_symm_apply _

theorem rareCenteredSmoothPeriodization_l2_norm_sq (L : ℝ) [Fact (0 < L)]
    {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    ‖torusInitialDataL2 (rareCenteredSmoothPeriodization L hf hFc hSupp)‖^2 =
      ∫ x : Coordinates 4, ‖f x‖^2 := by
  let F := rareCenteredSmoothPeriodization L hf hFc hSupp
  let v := torusInitialDataL2 F
  let π := torusProjection4 L
  let E := centeredFundamentalCell4 L
  let μ : Measure (Coordinates 4) := volume.restrict E
  have hMP := torusProjection4_centered_measurePreserving L
  have hF := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure (PAMTorus L)) F
  have hF' : ⇑v =ᵐ[(volume : Measure (PAMTorus L))] F := hF
  have hMeas : AEStronglyMeasurable (fun x : PAMTorus L => ‖F x‖^2)
      ((volume : Measure (PAMTorus L))) := (F.continuous.norm.pow 2).aestronglyMeasurable
  rw [← hMP.map_eq] at hMeas
  change ‖v‖^2 = _
  rw [← complexL2_integral_norm_sq,integral_congr_ae (hF'.mono fun _ hz => by rw [hz]),← hMP.map_eq,
    integral_map hMP.measurable.aemeasurable hMeas]
  change (∫ x, ‖F (π x)‖^2 ∂μ) = _
  have hEq : (fun x => ‖F (π x)‖^2) =ᵐ[μ] fun x => ‖f x‖^2 := by
    filter_upwards [ae_restrict_mem (centeredFundamentalCell4_measurable L)] with x hx
    rw [rareCenteredSmoothPeriodization_projection L hf hFc hSupp hx]
  rw [integral_congr_ae hEq]
  have hZero : (∫ x in Eᶜ, ‖f x‖^2) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx' : f x = 0 := by
      by_contra hn
      exact hx (rareCenteredOpenCell_subset L (hSupp (subset_tsupport _ hn)))
    simp [hx']
  change (∫ x in E, ‖f x‖^2) = _
  rw [← integral_add_compl (μ := (volume : Measure (Coordinates 4))) (centeredFundamentalCell4_measurable L)
    ((hf.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hFc.comp_left (g := fun w : ℂ => ‖w‖ ^ (2 : ℕ)) (by simp))),hZero,add_zero]

end FixedMass
