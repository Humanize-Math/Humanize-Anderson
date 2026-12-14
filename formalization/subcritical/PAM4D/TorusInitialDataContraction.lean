import PAM4D.TorusCompactSpectralProbe
import PAM4D.TorusGaussianSpectralMultiplier
import PAM4D.BridgeWeakerSobolev
import PAM4D.L2ProductMarginal

/-! Fixed-period initial-data contraction in time and endpoint Fourier coordinates. -/

open Filter Function MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace PAM4D

abbrev TorusInitialDataFrequency := ℝ × Grid 4
def torusInitialDataFrequencyMeasure : Measure TorusInitialDataFrequency :=
  (volume : Measure ℝ).prod Measure.count
abbrev TorusInitialDataH7Part := Lp ℝ 2 torusInitialDataFrequencyMeasure
abbrev TorusInitialDataH7 := Bool → TorusInitialDataH7Part
abbrev TorusInitialDataTestPart := Lp ℝ 2 (Measure.count : Measure (Grid 4))

local instance torusInitialDataContractionLocal1 : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
local instance torusInitialDataContractionLocal2 : SFinite torusInitialDataFrequencyMeasure := by unfold torusInitialDataFrequencyMeasure; infer_instance
local instance torusInitialDataContractionLocal3 : SFinite torusResidualFrequencyMeasure := by unfold torusResidualFrequencyMeasure; infer_instance
local instance torusInitialDataContractionLocal4 : MeasureTheory.IsSeparable torusInitialDataFrequencyMeasure := by unfold torusInitialDataFrequencyMeasure; infer_instance
local instance torusInitialDataContractionLocal5 : MeasureTheory.IsSeparable torusResidualFrequencyMeasure := by unfold torusResidualFrequencyMeasure; infer_instance
local instance torusInitialDataContractionLocal6 : SecondCountableTopology TorusInitialDataH7Part := inferInstance
local instance torusInitialDataContractionLocal7 : SecondCountableTopology CompactTimeH7 := inferInstance
local instance torusInitialDataContractionLocal8 : MeasurableSpace CompactTimeH7 := borel _
local instance torusInitialDataContractionLocal9 : BorelSpace CompactTimeH7 := ⟨rfl⟩
instance : MeasurableSpace TorusInitialDataH7Part := borel _
instance : BorelSpace TorusInitialDataH7Part := ⟨rfl⟩
instance : BorelSpace TorusInitialDataH7 := Pi.borelSpace

private theorem torusModeCount_product : (Measure.count : Measure (Grid 4)).prod Measure.count =
    (Measure.count : Measure (Grid 4×Grid 4)) := by
  apply Measure.ext_of_singleton
  rintro ⟨k,l⟩
  rw [show ({(k,l)} : Set (Grid 4×Grid 4)) = {k} ×ˢ {l} by ext p; simp,
    Measure.prod_prod,Measure.count_singleton,Measure.count_singleton,one_mul]
  rw [Set.singleton_prod_singleton,Measure.count_singleton]

private def torusInitialDataProdAssoc : (TorusInitialDataFrequency × Grid 4) ≃ᵐ TorusResidualFrequency :=
  MeasurableEquiv.prodAssoc

private theorem torusInitialDataProdAssoc_preserving : MeasurePreserving torusInitialDataProdAssoc
    (torusInitialDataFrequencyMeasure.prod Measure.count) torusResidualFrequencyMeasure := by
  unfold torusInitialDataFrequencyMeasure torusResidualFrequencyMeasure torusInitialDataProdAssoc
  rw [← torusModeCount_product]
  exact measurePreserving_prodAssoc _ _ _

def torusInitialDataModeSquare (L : ℝ) (k : Grid 4) : ℝ :=
  ∑ j : Fin 4, (gridPoint (2*Real.pi/L) k j)^2

theorem torusInitialDataModeSquare_nonneg (L : ℝ) (k : Grid 4) : 0 ≤ torusInitialDataModeSquare L k := by
  unfold torusInitialDataModeSquare
  positivity

private def torusInitialDataOutBase (L : ℝ) (z : TorusInitialDataFrequency) : ℝ :=
  1 + torusInitialDataModeSquare L z.2 + z.1^2

private def torusInitialDataTestBase (L : ℝ) (l : Grid 4) : ℝ := 1 + torusInitialDataModeSquare L l

def torusInitialDataOutWeight (L : ℝ) (z : TorusInitialDataFrequency) : ℝ :=
  (torusInitialDataOutBase L z) ^ (-(7:ℝ)/2)

def torusInitialDataTestWeight (L : ℝ) (l : Grid 4) : ℝ :=
  (torusInitialDataTestBase L l) ^ ((7:ℝ)/2)

def torusInitialDataRatio (L : ℝ) (z : TorusInitialDataFrequency × Grid 4) : ℝ :=
  ((torusInitialDataOutBase L z.1 + torusInitialDataModeSquare L z.2) /
    (torusInitialDataOutBase L z.1 * torusInitialDataTestBase L z.2)) ^ ((7:ℝ)/2)

theorem torusInitialDataRatio_measurable (L : ℝ) : Measurable (torusInitialDataRatio L) := by
  have hM : Measurable (torusInitialDataModeSquare L) := measurable_of_countable _
  unfold torusInitialDataRatio torusInitialDataOutBase torusInitialDataTestBase
  fun_prop

theorem torusInitialDataRatio_norm_le_one (L : ℝ) (z : TorusInitialDataFrequency × Grid 4) :
    ‖torusInitialDataRatio L z‖ ≤ 1 := by
  have hK := torusInitialDataModeSquare_nonneg L z.1.2
  have hL := torusInitialDataModeSquare_nonneg L z.2
  let r := (1+torusInitialDataModeSquare L z.1.2+z.1.1^2+torusInitialDataModeSquare L z.2)/
    ((1+torusInitialDataModeSquare L z.1.2+z.1.1^2)*(1+torusInitialDataModeSquare L z.2))
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ 1 := (div_le_one (by positivity)).2 (by
    nlinarith [mul_nonneg hK hL,mul_nonneg (sq_nonneg z.1.1) hL])
  change ‖r ^ ((7:ℝ)/2)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr₀ _)]
  exact Real.rpow_le_one hr₀ hr (by norm_num)

set_option maxHeartbeats 850000 in
theorem torusInitialDataRatio_weight (L : ℝ) (z : TorusInitialDataFrequency) (l : Grid 4) :
    torusInitialDataRatio L (z,l) * torusCompactOperatorWeight L (z.1,(z.2,l)) *
      torusInitialDataTestWeight L l = torusInitialDataOutWeight L z := by
  let A := torusInitialDataOutBase L z
  let B := torusInitialDataTestBase L l
  let D := A + torusInitialDataModeSquare L l
  have hK := torusInitialDataModeSquare_nonneg L z.2
  have hL := torusInitialDataModeSquare_nonneg L l
  have hA : 0 < A := by unfold A torusInitialDataOutBase; positivity
  have hB : 0 < B := by unfold B torusInitialDataTestBase; positivity
  have hD : 0 < D := by unfold D; positivity
  have hW : torusCompactOperatorWeight L (z.1,(z.2,l)) = D^(-(7:ℝ)/2) := by
    rw [torusCompactOperatorWeight_eq_realTime,torusRealTimeCompactEquiv_apply]
    change Real.sqrt ((1+z.1^2+(∑ j : Fin 8,
      (gridPoint (2*Real.pi/L) (periodLiftOperatorGrid z.2 l) j)^2))^(-(7:ℝ))) = _
    have h₁ : 1+z.1^2+(∑ j : Fin 8, (gridPoint (2*Real.pi/L) (periodLiftOperatorGrid z.2 l) j)^2) = D := by
      unfold D A torusInitialDataOutBase torusInitialDataModeSquare
      rw [Fin.sum_univ_add (a := 4) (b := 4)]
      simp only [gridPoint,periodLiftOperatorGrid,periodLiftEndpointJoin_castAdd,
        periodLiftEndpointJoin_natAdd,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq]
      ring
    rw [h₁,Real.sqrt_eq_rpow,← Real.rpow_mul hD.le]
    congr 1
    ring
  rw [hW]
  change (D/(A*B))^((7:ℝ)/2)*D^(-(7:ℝ)/2)*B^((7:ℝ)/2) = A^(-(7:ℝ)/2)
  rw [Real.div_rpow hD.le (mul_nonneg hA.le hB.le),Real.mul_rpow hA.le hB.le,
    show (-(7:ℝ)/2) = -((7:ℝ)/2) by ring,Real.rpow_neg hD.le,Real.rpow_neg hA.le]
  field_simp [(Real.rpow_pos_of_pos hA ((7:ℝ)/2)).ne',(Real.rpow_pos_of_pos hB ((7:ℝ)/2)).ne',
    (Real.rpow_pos_of_pos hD ((7:ℝ)/2)).ne']
  ring

private def torusInitialDataSpectralSplit : CompactTimeH7 →L[ℝ]
    Lp ℂ 2 (torusInitialDataFrequencyMeasure.prod (Measure.count : Measure (Grid 4))) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (E := ℂ) (p := 2) torusInitialDataProdAssoc
    torusInitialDataProdAssoc_preserving).toContinuousLinearMap

def torusInitialDataComponent (im : Bool) : ℂ →L[ℝ] ℝ :=
  if im then Complex.imCLM else Complex.reCLM

theorem torusInitialDataComponent_apply (im : Bool) (z : ℂ) :
    torusInitialDataComponent im z = (if im then z.im else z.re) := by cases im <;> rfl

private def torusInitialDataWeightedComponent (L : ℝ) (im : Bool) : CompactTimeH7 →L[ℝ]
    Lp ℝ 2 (torusInitialDataFrequencyMeasure.prod (Measure.count : Measure (Grid 4))) :=
  (boundedRealL2Multiply (torusInitialDataRatio L)
    (torusInitialDataRatio_measurable L) zero_le_one (torusInitialDataRatio_norm_le_one L)).comp
      (((torusInitialDataComponent im).compLpL 2 _).comp torusInitialDataSpectralSplit)

private theorem torusInitialDataWeightedComponent_coe (L : ℝ) (u : CompactTimeH7) (im : Bool) :
    ⇑(torusInitialDataWeightedComponent L im u) =ᵐ[torusInitialDataFrequencyMeasure.prod
      (Measure.count : Measure (Grid 4))] fun z =>
      torusInitialDataRatio L z * torusInitialDataComponent im (u (z.1.1,(z.1.2,z.2))) := by
  let μ := torusInitialDataFrequencyMeasure
  let ν : Measure (Grid 4) := Measure.count
  let e := torusInitialDataProdAssoc
  let C := torusInitialDataComponent im
  let M := boundedRealL2Multiply (μ := μ.prod ν) (torusInitialDataRatio L)
    (torusInitialDataRatio_measurable L) zero_le_one (torusInitialDataRatio_norm_le_one L)
  let S := torusInitialDataSpectralSplit u
  let V := (C.compLpL 2 (μ.prod ν)) S
  have hS : ⇑S =ᵐ[μ.prod ν] u ∘ e := Lp.coeFn_compMeasurePreserving u torusInitialDataProdAssoc_preserving
  have hV : ⇑V =ᵐ[μ.prod ν] fun z => C (u (z.1.1,(z.1.2,z.2))) := by
    filter_upwards [C.coeFn_compLpL S,hS] with z h₀ h₁
    change V z = C (S z) at h₀
    change S z = u (z.1.1,(z.1.2,z.2)) at h₁
    rw [h₀,h₁]
  filter_upwards [boundedRealL2Multiply_coe (torusInitialDataRatio_measurable L) zero_le_one
    (torusInitialDataRatio_norm_le_one L) V,hV] with z h₀ h₁
  change M V z = torusInitialDataRatio L z * V z at h₀
  change V z = C (u (z.1.1,(z.1.2,z.2))) at h₁
  change M V z = torusInitialDataRatio L z * C (u (z.1.1,(z.1.2,z.2)))
  rw [h₀,h₁]

def torusInitialDataRealMap (L : ℝ) (q : TorusInitialDataTestPart) (im : Bool) :
    CompactTimeH7 →L[ℝ] TorusInitialDataH7Part :=
  (productRealL2Marginal q).comp (torusInitialDataWeightedComponent L im)

theorem torusInitialDataRealMap_coe (L : ℝ) (q : TorusInitialDataTestPart) (u : CompactTimeH7) (im : Bool) :
    ⇑(torusInitialDataRealMap L q im u) =ᵐ[torusInitialDataFrequencyMeasure] fun z =>
      ∫ l, q l * (torusInitialDataRatio L (z,l) * torusInitialDataComponent im (u (z.1,(z.2,l))))
        ∂(Measure.count : Measure (Grid 4)) := by
  let F := torusInitialDataWeightedComponent L im u
  let C := torusInitialDataComponent im
  filter_upwards [productRealL2Marginal_coe q F,
    Measure.ae_ae_eq_curry_of_prod (torusInitialDataWeightedComponent_coe L u im)] with z hz h
  change productRealL2Marginal q F z = _
  rw [hz]
  exact integral_congr_ae (h.mono fun l hl => by
    change F (z,l) = torusInitialDataRatio L (z,l) * C (u (z.1,(z.2,l))) at hl
    change q l * F (z,l) = _
    rw [hl])

theorem torusInitialDataRealMap_raw_integrable (L : ℝ) (q : TorusInitialDataTestPart) (u : CompactTimeH7) (im : Bool)
    (U : TorusResidualFrequency → ℂ) (Q : Grid 4 → ℝ)
    (hu : ⇑u =ᵐ[torusResidualFrequencyMeasure] fun z => (torusCompactOperatorWeight L z:ℂ)*U z)
    (hq : ∀ l, q l = torusInitialDataTestWeight L l*Q l) :
    ∀ᵐ z ∂torusInitialDataFrequencyMeasure,
      Integrable (fun l => Q l*torusInitialDataComponent im (U (z.1,(z.2,l)))) (Measure.count : Measure (Grid 4)) := by
  let F := torusInitialDataWeightedComponent L im u
  let C := torusInitialDataComponent im
  have h := torusInitialDataProdAssoc_preserving.quasiMeasurePreserving.ae hu
  filter_upwards [productRealL2Marginal_integrable_ae q F,
    Measure.ae_ae_eq_curry_of_prod (torusInitialDataWeightedComponent_coe L u im),Measure.ae_ae_eq_curry_of_prod h]
    with z hI hF hU
  have hW : 0 < torusInitialDataOutWeight L z := by
    unfold torusInitialDataOutWeight torusInitialDataOutBase
    have := torusInitialDataModeSquare_nonneg L z.2
    positivity
  refine (hI.const_mul (torusInitialDataOutWeight L z)⁻¹).congr ?_
  filter_upwards [hF,hU] with l hl hU
  change F (z,l) = torusInitialDataRatio L (z,l) * C (u (z.1,(z.2,l))) at hl
  change u (z.1,(z.2,l)) = (torusCompactOperatorWeight L (z.1,(z.2,l)):ℂ)*U (z.1,(z.2,l)) at hU
  change (torusInitialDataOutWeight L z)⁻¹ * (q l * F (z,l)) = _
  rw [hq,hl,hU]
  have hC : C ((torusCompactOperatorWeight L (z.1,(z.2,l)):ℂ)*U (z.1,(z.2,l))) =
      torusCompactOperatorWeight L (z.1,(z.2,l))*C (U (z.1,(z.2,l))) :=
    map_smul C _ _
  rw [hC]
  have h₀ := torusInitialDataRatio_weight L z l
  calc
    _ = (torusInitialDataOutWeight L z)⁻¹ * ((torusInitialDataRatio L (z,l)*
        torusCompactOperatorWeight L (z.1,(z.2,l))*torusInitialDataTestWeight L l) *
        (Q l*C (U (z.1,(z.2,l))))) := by ring
    _ = _ := by rw [h₀,← mul_assoc,inv_mul_cancel₀ hW.ne',one_mul]

theorem torusInitialDataRealMap_weighted (L : ℝ) (q : TorusInitialDataTestPart) (u : CompactTimeH7) (im : Bool)
    (U : TorusResidualFrequency → ℂ) (Q : Grid 4 → ℝ)
    (hu : ⇑u =ᵐ[torusResidualFrequencyMeasure] fun z => (torusCompactOperatorWeight L z:ℂ)*U z)
    (hq : ∀ l, q l = torusInitialDataTestWeight L l*Q l) :
    ⇑(torusInitialDataRealMap L q im u) =ᵐ[torusInitialDataFrequencyMeasure] fun z =>
      torusInitialDataOutWeight L z * ∫ l, Q l*torusInitialDataComponent im (U (z.1,(z.2,l)))
        ∂(Measure.count : Measure (Grid 4)) := by
  let e := torusInitialDataProdAssoc
  have h := torusInitialDataProdAssoc_preserving.quasiMeasurePreserving.ae hu
  filter_upwards [torusInitialDataRealMap_coe L q u im,Measure.ae_ae_eq_curry_of_prod h] with z hz hU
  change torusInitialDataRealMap L q im u z = _
  rw [hz,← integral_const_mul]
  apply integral_congr_ae
  refine hU.mono fun l hl => ?_
  change u (z.1,(z.2,l)) = (torusCompactOperatorWeight L (z.1,(z.2,l)):ℂ)*U (z.1,(z.2,l)) at hl
  change q l * (torusInitialDataRatio L (z,l) * torusInitialDataComponent im (u (z.1,(z.2,l)))) = _
  rw [hq,hl]
  change _ * (_ * torusInitialDataComponent im (torusCompactOperatorWeight L (z.1,(z.2,l)) • U (z.1,(z.2,l)))) = _
  rw [map_smul,smul_eq_mul,← torusInitialDataRatio_weight L z l]
  ring

def torusInitialDataMap (L : ℝ) (q : Bool → TorusInitialDataTestPart) : CompactTimeH7 →L[ℝ] TorusInitialDataH7 :=
  ContinuousLinearMap.pi fun im =>
    let M₁ := torusInitialDataRealMap L (q false) im
    let M₂ := torusInitialDataRealMap L (q true) (!im)
    if im then M₁+M₂ else M₁-M₂

def torusInitialDataJointMap {I : Type*} [Fintype I] (L : ℝ) (q : I → Bool → TorusInitialDataTestPart) :
    CompactTimeH7 →L[ℝ] (CompactTimeH7 × (I → TorusInitialDataH7)) :=
  (ContinuousLinearMap.id ℝ CompactTimeH7).prod (ContinuousLinearMap.pi fun i => torusInitialDataMap L (q i))

local instance torusInitialDataContractionLocal10 {I : Type*} [Fintype I] : BorelSpace (I → TorusInitialDataH7) := Pi.borelSpace

theorem ConvergesInLaw.torusInitialDataJoint {Ω J I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : ProbabilityMeasure Ω} {l : Filter J} {X : J → Ω → CompactTimeH7} {Y : Ω → CompactTimeH7}
    {hX : ∀ j, Measurable (X j)} {hY : Measurable Y} (h : ConvergesInLaw P l hX hY)
    (L : ℝ) (q : I → Bool → TorusInitialDataTestPart) :
    ConvergesInLaw P l (fun j => (torusInitialDataJointMap L q).continuous.measurable.comp (hX j))
      ((torusInitialDataJointMap L q).continuous.measurable.comp hY) :=
  h.map (torusInitialDataJointMap L q).continuous

end PAM4D
