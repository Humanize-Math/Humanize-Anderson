import FixedMass.RareRayleighBoundedZoom
import FixedMass.RareRayleighLimitPairings
import FixedMass.RareSpatialDilation

/-! The exact chart integral for the multiplication part of a bounded
zoom Rayleigh test and its perturbation by a locally uniform error. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareRayleigh_chart_potential_pairing {L : ℝ} [Fact (0 < L)]
    (U : UnitTorusOperator) (a : UnitTorus → ℝ) (u : UnitTorusL2) (e : EuclideanRealL2)
    (hu : rareTorusRescaling L u = rareCenteredComplexRestriction L e)
    (he : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → e x = 0)
    (ha : ⇑(U u) =ᵐ[(volume : Measure UnitTorus)] fun x => (a x : ℂ)*u x) :
    (⟪u,U u⟫_ℂ).re = (∫ x, a (rareTorusDilation L (torusProjection4 L x))*(e x)^2) ∧
      Integrable (fun x => a (rareTorusDilation L (torusProjection4 L x))*(e x)^2) := by
  let S := rareTorusRescaling L
  let w := S u
  let v := S (U u)
  let P := torusProjection4 L
  let F (z : PAMTorus L) := ⟪w z,v z⟫_ℂ
  have hInt : Integrable F := L2.integrable_inner w v
  have h₁ : ∀ᵐ z ∂(volume : Measure (PAMTorus L)), v z =
      (a (rareTorusDilation L z) : ℂ)*w z := by
    change ⇑v =ᵐ[(volume : Measure (PAMTorus L))] _
    change ⇑(S (U u)) =ᵐ[(volume : Measure (PAMTorus L))] _
    rw [← rareTransportOperator_apply]
    exact rareTransportOperator_coe_of_multiplication L U (fun x => (a x : ℂ)) u ha
  have h₂ : ∀ᵐ z ∂(volume : Measure (PAMTorus L)), w z =
      (e (rareCenteredRepresentative L z) : ℂ) := by
    change ⇑(S u) =ᵐ[(volume : Measure (PAMTorus L))] _
    change ⇑(rareTorusRescaling L u) =ᵐ[(volume : Measure (PAMTorus L))] _
    rw [hu]
    have hC : ⇑(rareCenteredComplexRestriction L e) =ᵐ[(volume : Measure (PAMTorus L))]
        fun z => (rareCenteredTorusRestriction L e z : ℂ) :=
      Complex.ofRealCLM.coeFn_compLpL (rareCenteredTorusRestriction L e)
    exact hC.trans ((rareCenteredTorusRestriction_coe L e).mono fun z hz => congrArg Complex.ofReal hz)
  have hMP := torusProjection4_centered_measurePreserving L
  have hMap : (∫ x in centeredFundamentalCell4 L,F (P x)) = ∫ z,F z := by
    have hM : AEStronglyMeasurable F
        (Measure.map P (volume.restrict (centeredFundamentalCell4 L))) := by
      rw [hMP.map_eq]
      exact hInt.aestronglyMeasurable
    have h := integral_map hMP.measurable.aemeasurable hM
    rw [hMP.map_eq] at h
    exact h.symm
  have hF : (fun x => (F (P x)).re) =ᵐ[volume.restrict (centeredFundamentalCell4 L)]
      fun x => a (rareTorusDilation L (P x))*(e x)^2 := by
    filter_upwards [hMP.quasiMeasurePreserving.ae h₁,hMP.quasiMeasurePreserving.ae h₂,
      ae_restrict_mem (centeredFundamentalCell4_measurable L)] with x hx₁ hx₂ hx
    change (⟪w (P x),v (P x)⟫_ℂ).re = _
    rw [hx₁,hx₂,rareCenteredRepresentative_projection L hx,RCLike.inner_apply]
    change (((a (rareTorusDilation L (P x)) : ℂ)*(e x : ℂ))*conj (e x : ℂ)).re = _
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
    ring
  have hComp : Integrable (F ∘ P) (volume.restrict (centeredFundamentalCell4 L)) :=
    (hMP.integrable_comp hInt.aestronglyMeasurable).mpr hInt
  have hRe : (∫ x in centeredFundamentalCell4 L,(F (P x)).re) =
      (∫ x in centeredFundamentalCell4 L,F (P x)).re :=
    integral_re hComp
  let g (x : Coordinates 4) := a (rareTorusDilation L (P x))*(e x)^2
  have hZero : (centeredFundamentalCell4 L).indicator g =ᵐ[volume] g := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ centeredFundamentalCell4 L
    · rw [indicator_of_mem h]
    · rw [indicator_of_not_mem h]
      change 0 = a (rareTorusDilation L (P x))*(e x)^2
      rw [hx h,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
  refine ⟨?_,?_⟩
  · rw [← S.inner_map_map u (U u),L2.inner_def]
    change (∫ z,F z).re = ∫ x,g x
    rw [← hMap,← hRe,integral_congr_ae hF,← integral_indicator (centeredFundamentalCell4_measurable L)]
    exact integral_congr_ae hZero
  · have hG : IntegrableOn g (centeredFundamentalCell4 L) :=
      (Complex.reCLM.integrable_comp hComp).congr hF
    exact (hG.integrable_indicator (centeredFundamentalCell4_measurable L)).congr hZero

theorem rareRayleigh_chart_potential_le {L τ err : ℝ} [Fact (0 < L)]
    (U : UnitTorusOperator) (a : UnitTorus → ℝ) (u : UnitTorusL2) (e : EuclideanRealL2)
    (hu : rareTorusRescaling L u = rareCenteredComplexRestriction L e)
    (he : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → e x = 0)
    (ha : ⇑(U u) =ᵐ[(volume : Measure UnitTorus)] fun x => (a x : ℂ)*u x)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume) (hLp : MemLp (⇑e) 4 volume)
    (hNear : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), e x ≠ 0 →
      τ*a (rareTorusDilation L (torusProjection4 L x)) ≤ h x+err) :
    τ*(⟪u,U u⟫_ℂ).re ≤ (∫ x, h x*(e x)^2)+err*‖u‖^(2 : ℕ) := by
  have hPair := rareRayleigh_chart_potential_pairing U a u e hu he ha
  have hSq : Integrable (fun x => (e x)^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (Lp.memLp e).integrable_norm_pow (p := 2) (by decide)
  have hSq2 : MemLp (fun x => (e x)^2) 2 volume := by
    apply (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable e |>.pow 2)).mpr
    change Integrable (fun x => ((e x)^2)^2)
    have hEq : (fun x => ((e x)^2)^2) = fun x => ‖e x‖ ^ (4 : ℕ) := by
      funext x
      rw [Real.norm_eq_abs,show |e x| ^ (4 : ℕ) = (|e x| ^ (2 : ℕ)) ^ (2 : ℕ) by rw [← pow_mul],sq_abs]
    rw [hEq]
    exact hLp.integrable_norm_pow (p := 4) (by decide)
  have hProd : Integrable (fun x => h x*(e x)^2) := hh.integrable_mul hSq2
  have hNorm' : ‖u‖ = ‖e‖ := by
    rw [← (rareTorusRescaling L).norm_map u,hu]
    exact rareCenteredComplexRestriction_norm_eq e (centeredTorusL2Embedding_restriction_eq_of_support L e he)
  have hNorm : (∫ x, (e x)^2) = ‖u‖ ^ (2 : ℕ) := by
    rw [hNorm',← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change (e x)^2 = ⟪e x,e x⟫_ℝ
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [hPair.1,← integral_const_mul,← hNorm,← integral_const_mul,← integral_add hProd (hSq.const_mul err)]
  refine integral_mono_ae (hPair.2.const_mul τ) (hProd.add (hSq.const_mul err)) ?_
  filter_upwards [hNear] with x hx
  have hLe (hx₀ : e x ≠ 0) := mul_le_mul_of_nonneg_right (hx hx₀) (sq_nonneg (e x))
  by_cases h₀ : e x = 0
  · simp [h₀]
  · simpa only [add_mul,mul_assoc] using hLe h₀

end FixedMass
