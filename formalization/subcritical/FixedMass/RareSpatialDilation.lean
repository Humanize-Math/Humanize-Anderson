import FixedMass.RareRescaling
import PAM4D.Scaling
import PAM4D.TorusSmoothCoefficient

/-! Identification of the spectral rescaling with the physical spatial
dilation and its action on the screened multiplication potentials. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

def rareTorusDilation (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) : UnitTorus :=
  fun i => AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero (x i)

theorem continuous_rareTorusDilation (L : ℝ) [Fact (0 < L)] : Continuous (rareTorusDilation L) :=
  continuous_pi fun i =>
    (AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero).continuous.comp
      (continuous_apply i)

theorem rareTorusDilation_projection (L : ℝ) [Fact (0 < L)] (x : Coordinates 4) :
    rareTorusDilation L (torusProjection4 L x) = torusProjection4 1 (L⁻¹ • x) := by
  funext i
  change AddCircle.homeomorphAddCircle L (1 : ℝ) _ _ (x i : AddCircle L) =
    ((L⁻¹ * x i : ℝ) : AddCircle (1 : ℝ))
  rw [AddCircle.homeomorphAddCircle_apply_mk,mul_one,mul_comm]

theorem integral_rareTorusDilation (L : ℝ) [Fact (0 < L)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitTorus → E} (hf : StronglyMeasurable f) :
    (∫ x, f x) = (L⁻¹ ^ 4 : ℝ) • ∫ x, f (rareTorusDilation L x) := by
  have hL : 0 < L := Fact.out
  letI : Fact (0 < (1 : ℝ) / L⁻¹) := ⟨div_pos zero_lt_one (inv_pos.mpr hL)⟩
  have h := torusIntegral_dilation (L := 1) (ε := L⁻¹) (inv_pos.mpr hL) hf
  rw [one_div, inv_inv] at h
  simp_rw [← rareTorusDilation_projection L] at h
  have hP := torusProjection4_measurePreserving L
  have hM : AEStronglyMeasurable (f ∘ rareTorusDilation L) (volume : Measure (PAMTorus L)) :=
    (hf.comp_measurable (continuous_rareTorusDilation L).measurable).aestronglyMeasurable
  rw [← hP.map_eq] at hM
  have hI := integral_map hP.measurable.aemeasurable hM
  rw [hP.map_eq] at hI
  exact h.trans (congrArg (fun z : E => (L⁻¹ ^ 4 : ℝ) • z) hI.symm)

theorem rareTorusDilation_measurePreserving (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (rareTorusDilation L) (volume : Measure (PAMTorus L))
      (ENNReal.ofReal (L ^ 4) • (volume : Measure UnitTorus)) := by
  have hL : 0 < L := Fact.out
  have hD := (continuous_rareTorusDilation L).measurable
  refine ⟨hD,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hD hs,Measure.smul_apply,smul_eq_mul]
  refine (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))).1 ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hL.le _)]
  let F : UnitTorus → ℝ := s.indicator (fun _ => 1)
  have hF : StronglyMeasurable F := stronglyMeasurable_const.indicator hs
  have hInt : (volume : Measure UnitTorus).real s =
      L⁻¹ ^ 4 * (volume : Measure (PAMTorus L)).real (rareTorusDilation L ⁻¹' s) := by
    have h := integral_rareTorusDilation L hF
    change (∫ x, s.indicator (fun _ => (1 : ℝ)) x) =
      (L⁻¹ ^ 4 : ℝ) • ∫ x, (s.indicator (fun _ => (1 : ℝ)) ∘ rareTorusDilation L) x at h
    simp only [Function.comp_apply,← indicator_comp_right] at h
    rw [integral_indicator hs,integral_indicator (hD hs)] at h
    simp only [Function.comp_apply,setIntegral_const] at h
    simpa only [smul_eq_mul,mul_one] using h
  change (volume : Measure (PAMTorus L)).real (rareTorusDilation L ⁻¹' s) =
    L ^ 4 * (volume : Measure UnitTorus).real s
  rw [hInt,← mul_assoc,← mul_pow,mul_inv_cancel₀ hL.ne',one_pow,one_mul]

private theorem rareTorusDilation_mode (L : ℝ) [Fact (0 < L)] (k : Grid 4) (x : PAMTorus L) :
    torusOperatorModeFn L k x = ((L⁻¹ ^ 2 : ℝ) : ℂ) * torusOperatorModeFn 1 k (rareTorusDilation L x) := by
  obtain ⟨y,rfl⟩ := (by exact ⟨torusRepresentative4 L x,torusProjection4_representative L x⟩ :
    ∃ y, torusProjection4 L y = x)
  rw [rareTorusDilation_projection]
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change fourier (k i) (y i : AddCircle L) =
    fourier (k i) ((L⁻¹ * y i : ℝ) : AddCircle (1 : ℝ))
  rw [fourier_coe_apply,fourier_coe_apply]
  apply congrArg Complex.exp
  push_cast
  ring

/-- In physical coordinates the Fourier rescaling is the spatial
composition with the inverse dilation and its (L^2) normalizing factor. -/
theorem rareTorusRescaling_coe (L : ℝ) [Fact (0 < L)] (f : UnitTorusL2) :
    ⇑(rareTorusRescaling L f) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x => ((L⁻¹ ^ 2 : ℝ) : ℂ) * f (rareTorusDilation L x) := by
  have hL : 0 < L := Fact.out
  let c : ℝ := L⁻¹ ^ 2
  let D := rareTorusDilation L
  have hMP := rareTorusDilation_measurePreserving L
  have hMem : MemLp (f ∘ D) 2 (volume : Measure (PAMTorus L)) :=
    ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hMP
  let F : PhysicalTorusL2 L := (c : ℂ) • hMem.toLp (f ∘ D)
  have hF : ⇑F =ᵐ[(volume : Measure (PAMTorus L))] fun x => (c : ℂ) * f (D x) := by
    filter_upwards [Lp.coeFn_smul (c : ℂ) (hMem.toLp (f ∘ D)), hMem.coeFn_toLp] with x h₁ h₂
    rw [h₁,Pi.smul_apply,h₂]
    rfl
  have hEq : rareTorusRescaling L f = F := by
    apply (torusOperatorFourierBasis L).repr.injective
    ext k
    rw [rareTorusRescaling_repr,torusSmoothBasis_repr,torusSmoothBasis_repr]
    rw [integral_congr_ae (hF.mono fun x hx => congrArg (conj (torusOperatorModeFn L k x) * ·) hx)]
    let g (x : UnitTorus) := conj (torusOperatorModeFn 1 k x) * f x
    have hg : StronglyMeasurable g :=
      ((Complex.continuous_conj.comp (torusSmoothMode_continuous k)).measurable.mul
        (Lp.stronglyMeasurable f).measurable).stronglyMeasurable
    have hInt := integral_rareTorusDilation L hg
    have hId (x : PAMTorus L) : conj (torusOperatorModeFn L k x) * ((c : ℂ) * f (D x)) =
        ((L⁻¹ ^ 4 : ℝ) : ℂ) * g (D x) := by
      rw [rareTorusDilation_mode,map_mul,Complex.conj_ofReal]
      dsimp only [c,D,g]
      rw [← show L⁻¹ ^ 2 * L⁻¹ ^ 2 = L⁻¹ ^ 4 by ring,Complex.ofReal_mul]
      ring
    simp_rw [hId,integral_const_mul]
    exact hInt
  simpa only [hEq] using hF

theorem rareTransportOperator_coe_of_multiplication (L : ℝ) [Fact (0 < L)]
    (U : UnitTorusOperator) (a : UnitTorus → ℂ) (f : UnitTorusL2)
    (hU : ⇑(U f) =ᵐ[(volume : Measure UnitTorus)] fun x => a x * f x) :
    ⇑(rareTransportOperator L U (rareTorusRescaling L f)) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x => a (rareTorusDilation L x) * rareTorusRescaling L f x := by
  have hMP := rareTorusDilation_measurePreserving L
  have hQ : Measure.QuasiMeasurePreserving (rareTorusDilation L) (volume : Measure (PAMTorus L)) volume := by
    refine ⟨hMP.measurable,?_⟩
    rw [hMP.map_eq]
    exact Measure.smul_absolutelyContinuous
  rw [rareTransportOperator_apply]
  have hAe : ∀ᵐ x ∂(volume : Measure (PAMTorus L)),
      U f (rareTorusDilation L x) = a (rareTorusDilation L x) * f (rareTorusDilation L x) := hQ.ae hU
  filter_upwards [rareTorusRescaling_coe L (U f),rareTorusRescaling_coe L f,hAe] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  ring

end FixedMass
