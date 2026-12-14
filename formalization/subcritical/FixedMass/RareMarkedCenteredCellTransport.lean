import FixedMass.RareMarkedCellBound
import FixedMass.RareRayleighDilationBall
import FixedMass.RareCenteredTestedLaplacian

/-! Transport of the physical marked cell and exterior estimates through
the centered Euclidean chart. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ComplexConjugate ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance rareMarkedCenteredCellTransportUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2400000 in
/-- Restriction of a centered realification to a physical set is bounded
by the unit-torus mass on its image. -/
theorem rareCenteredUnitRealification_integral_sq_le_restricted
    (L : ℝ) [Fact (0 < L)] (u : UnitTorusL2) (E : Set (Coordinates 4)) (hE : MeasurableSet E)
    (F : Set UnitTorus) (hF : MeasurableSet F)
    (hImage : ∀ x ∈ centeredFundamentalCell4 L, x ∈ E → rareTorusDilation L (torusProjection4 L x) ∈ F) :
    (∫ x in E,(rareCenteredUnitRealification L u x)^2) ≤ ‖restrictedTorusL2 F hF u‖^2 := by
  let C := centeredFundamentalCell4 L
  let ν : Measure (Coordinates 4) := volume
  let μ : Measure (PAMTorus L) := volume
  let D := rareTorusDilation L
  let π := torusProjection4 L
  let J := rareTorusRescaling L
  let v := restrictedTorusL2 F hF u
  let R (w : UnitTorusL2) := Complex.reCLM.compLpL 2 μ (J w)
  let Z := rareCenteredUnitRealification L
  have hC : MeasurableSet C := centeredFundamentalCell4_measurable L
  have hπ := torusProjection4_centered_measurePreserving L
  have hD := rareTorusDilation_measurePreserving L
  have hDQ : Measure.QuasiMeasurePreserving D μ (volume : Measure UnitTorus) := by
    refine ⟨hD.measurable,?_⟩
    rw [hD.map_eq]
    exact Measure.smul_absolutelyContinuous
  have hV : ⇑v =ᵐ[(volume : Measure UnitTorus)] F.indicator u := MemLp.coeFn_toLp _
  have hOn : ∀ᵐ x ∂(ν.restrict C), x ∈ E → R u (π x) = R v (π x) := by
    filter_upwards [hπ.quasiMeasurePreserving.ae (Complex.reCLM.coeFn_compLpL (J u)),
      hπ.quasiMeasurePreserving.ae (Complex.reCLM.coeFn_compLpL (J v)),
      hπ.quasiMeasurePreserving.ae (rareTorusRescaling_coe L u),
      hπ.quasiMeasurePreserving.ae (rareTorusRescaling_coe L v),
      hπ.quasiMeasurePreserving.ae (hDQ.ae hV),ae_restrict_mem hC]
      with x hRu hRv hJu hJv hVx hxC hxE
    change R u (π x) = (J u (π x)).re at hRu
    change R v (π x) = (J v (π x)).re at hRv
    change J u (π x) = ((L⁻¹^2:ℝ):ℂ)*u (D (π x)) at hJu
    change J v (π x) = ((L⁻¹^2:ℝ):ℂ)*v (D (π x)) at hJv
    change v (D (π x)) = F.indicator u (D (π x)) at hVx
    rw [hRu,hRv,hJu,hJv,hVx,indicator_of_mem (hImage x hxC hxE)]
  have hZ (w : UnitTorusL2) : ⇑(Z w) =ᵐ[ν] C.indicator (fun x => R w (π x)) :=
    centeredTorusL2Embedding_coe L (R w)
  have hEq : ⇑(Z u) =ᵐ[ν.restrict E] ⇑(Z v) := by
    apply (ae_restrict_iff' hE).2
    filter_upwards [hZ u,hZ v,(ae_restrict_iff' hC).1 hOn] with x hZu hZv hx hxE
    rw [hZu,hZv]
    by_cases hxC : x ∈ C
    · rw [indicator_of_mem hxC,indicator_of_mem hxC,hx hxC hxE]
    · rw [indicator_of_not_mem hxC,indicator_of_not_mem hxC]
  calc
    _ = ∫ x in E,(Z v x)^2 := integral_congr_ae (hEq.mono fun _ hx => congrArg (· ^ (2:ℕ)) hx)
    _ ≤ ∫ x,(Z v x)^2 := setIntegral_le_integral (rareEuclideanL2_integrable_sq (Z v))
      (.of_forall fun x => sq_nonneg (Z v x))
    _ = ‖Z v‖^2 := rareL2_integral_sq (Z v)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (rareCenteredUnitRealification_norm_le L v) 2

set_option maxHeartbeats 1400000 in
/-- The pointwise bound on a Euclidean chart test, in the unit-torus
normalization of its actual Fourier-domain representative. -/
theorem rareTorusUnscaling_norm_le_of_restriction (L : ℝ) [Fact (0 < L)]
    (u : UnitTorusL2) (f : EuclideanRealL2) {C : ℝ}
    (hRes : rareTorusRescaling L u = rareCenteredComplexRestriction L f)
    (hF : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖f x‖ ≤ C) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), ‖u y‖ ≤ L^2*C := by
  let D := rareTorusDilation L
  let μ : Measure (PAMTorus L) := volume
  let ν : Measure UnitTorus := volume
  have hL : 0 < L := Fact.out
  have hMeas : MeasurableSet {y : UnitTorus | ‖u y‖ ≤ L^2*C} := by
    exact measurableSet_le (Lp.stronglyMeasurable u).measurable.norm measurable_const
  have hD := rareTorusDilation_measurePreserving L
  apply (Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr (pow_pos hL 4)).ne').1
  rw [← hD.map_eq,ae_map_iff hD.measurable.aemeasurable hMeas]
  have hP := rareCenteredRepresentative_measurePreserving L
  have hQ : Measure.QuasiMeasurePreserving (rareCenteredRepresentative L) μ (volume : Measure (Coordinates 4)) := by
    refine ⟨hP.measurable,?_⟩
    rw [hP.map_eq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hU := rareTorusRescaling_coe L u
  rw [hRes] at hU
  filter_upwards [hQ.ae hF,hU,rareCenteredComplexRestriction_coe L f] with x hx hUx hFx
  change rareCenteredComplexRestriction L f x = ((L⁻¹^2:ℝ):ℂ)*u (D x) at hUx
  have hBound : (L⁻¹)^2*‖u (D x)‖ ≤ C := by
    rw [← Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) 2),← Complex.norm_real,
      ← norm_mul,← hUx,hFx,Complex.norm_real]
    exact hx
  change ‖u (D x)‖ ≤ L^2*C
  calc
    _ = L^2*((L⁻¹)^2*‖u (D x)‖) := by
      rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hL.ne',one_pow,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (sq_nonneg L)

end
end FixedMass
