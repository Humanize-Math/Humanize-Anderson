import FixedMass.RareExpandingHeatStrong
import FixedMass.PhysicalHeatKernelForm
import FixedMass.RarePhysicalKernelResolventIdentity

/-! Exact normalization of a physical heat vector on the common
centered Euclidean L² space. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rareCenteredUnitRealification (L : ℝ) [Fact (0 < L)] : UnitTorusL2 →L[ℝ] EuclideanRealL2 :=
  (centeredTorusL2Embedding L).toContinuousLinearMap ∘L
    (Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))) ∘L
      ((rareTorusRescaling L).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

theorem rareCenteredUnitRealification_coe (L : ℝ) [Fact (0 < L)] (f : UnitTorusL2) :
    ⇑(rareCenteredUnitRealification L f) =ᵐ[volume]
      (centeredFundamentalCell4 L).indicator
        (fun y => (((L⁻¹^2 : ℝ):ℂ)*f (torusProjection4 1 (L⁻¹ • y))).re) := by
  let μ : Measure (PAMTorus L) := volume
  let R := Complex.reCLM.compLpL 2 μ
  have hRe := Complex.reCLM.coeFn_compLpL (rareTorusRescaling L f)
  have hF := rareTorusRescaling_coe L f
  have hEval : ⇑(R (rareTorusRescaling L f)) =ᵐ[μ]
      fun y => (((L⁻¹^2 : ℝ):ℂ)*f (rareTorusDilation L y)).re := by
    refine hRe.trans ?_
    exact hF.mono fun y hy => congrArg Complex.re hy
  refine (centeredTorusL2Embedding_coe L (R (rareTorusRescaling L f))).trans ?_
  apply (ae_eq_restrict_iff_indicator_ae_eq (centeredFundamentalCell4_measurable L)).mp
  filter_upwards [(torusProjection4_centered_measurePreserving L).quasiMeasurePreserving.ae hEval] with y hy
  exact hy.trans (congrArg (fun z => (((L⁻¹^2 : ℝ):ℂ)*f z).re) (rareTorusDilation_projection L y))

def rareCenteredUnitHeatVector (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 < s) (x : Coordinates 4) :
    EuclideanRealL2 :=
  rareCenteredUnitRealification L (((L⁻¹^2 : ℝ):ℂ) • physicalHeatVector
    (mul_pos (pow_pos (inv_pos.mpr (Fact.out : 0 < L)) 2) hs) (torusProjection4 1 (L⁻¹ • x)))

set_option maxHeartbeats 1300000 in
theorem rareCenteredUnitHeatVector_coe (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 < s) (x : Coordinates 4) :
    ⇑(rareCenteredUnitHeatVector L hs x) =ᵐ[volume] rareExpandingHeatProfile L s x := by
  let r := L⁻¹
  have hL : 0 < L := Fact.out
  have hr : 0 < r := inv_pos.mpr hL
  let ht := mul_pos (pow_pos hr 2) hs
  let w := torusProjection4 1 (r • x)
  let f := ((r^2 : ℝ):ℂ) • physicalHeatVector ht w
  refine (rareCenteredUnitRealification_coe L f).trans ?_
  apply (ae_eq_restrict_iff_indicator_ae_eq (centeredFundamentalCell4_measurable L)).mp
  have hF : ⇑f =ᵐ[(volume : Measure UnitTorus)] fun y =>
      ((r^2 : ℝ):ℂ)*torusHeatKernel 1 (r^2*s) (w,y) := by
    filter_upwards [Lp.coeFn_smul ((r^2 : ℝ):ℂ) (physicalHeatVector ht w),
      eventuallyEq_physicalHeatVector ht w] with y hy hhy
    rw [hy,Pi.smul_apply,smul_eq_mul,hhy]
  have hMP := (rareTorusDilation_measurePreserving L).quasiMeasurePreserving.comp
    (torusProjection4_centered_measurePreserving L).quasiMeasurePreserving
  have hF' : ⇑f =ᵐ[ENNReal.ofReal (L^4) • (volume : Measure UnitTorus)] fun y =>
      ((r^2 : ℝ):ℂ)*torusHeatKernel 1 (r^2*s) (w,y) :=
    (Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr (pow_pos hL 4)).ne').2 hF
  filter_upwards [hMP.ae hF'] with y hy
  have hfy : f (torusProjection4 1 (r • y)) = ((r^2 : ℝ):ℂ)*
      torusHeatKernel 1 (r^2*s) (w,torusProjection4 1 (r • y)) := by
    rwa [Function.comp_apply,rareTorusDilation_projection] at hy
  rw [hfy]
  have hSub : w-torusProjection4 1 (r • y) = torusProjection4 1 (r • (x-y)) := by
    ext i
    change ((r*x i : ℝ):AddCircle (1:ℝ)) - ((r*y i : ℝ):AddCircle (1:ℝ)) =
      ((r*(x i-y i) : ℝ):AddCircle (1:ℝ))
    rw [← AddCircle.coe_sub,mul_sub]
  rw [torusHeatKernel,hSub,compactTorusHeat4_projection,periodHeat4Real_dilation hr]
  change (((r^2:ℝ):ℂ) * (((r^2:ℝ):ℂ) * ((r⁻¹^4*periodHeat4Real (1/r) s (x-y):ℝ):ℂ))).re =
    periodHeat4Real L s (x-y)
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,show 1/r = L by simp [r]]
  field_simp [hr.ne'] <;> ring

theorem exists_tendsto_rareCenteredUnitHeatVector (L s : ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {a : ℝ} (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hs : Tendsto s atTop (𝓝 a)) (x : Coordinates 4) :
    ∃ f : EuclideanRealL2, (⇑f =ᵐ[volume] fun y => euclideanHeat4 a (x-y)) ∧
      Tendsto (fun n => @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n) (hs₀ n) x) atTop (𝓝 f) := by
  obtain ⟨B,hB,hGauss⟩ := exists_rareExpandingHeatProfile_gaussian_bound ha x
  let c := 1/(128*a)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hGaussEuclid (y : Coordinates 4) : euclideanHeat4 a (x-y) ≤ B*gaussianProfile c y := by
    apply le_of_tendsto (tendsto_rareExpandingHeatProfile hL hs ha x y)
    filter_upwards [hL.eventually (eventually_ge_atTop (1:ℝ)),
      hs.eventually (Ioi_mem_nhds (show a/2 < a by linarith only [ha])),
      hs.eventually (Iio_mem_nhds (show a < 2*a by linarith only [ha]))] with n hn hLo hHi
    exact hGauss hn hLo.le hHi.le y
  have hM : Measurable (fun y => euclideanHeat4 a (x-y)) :=
    (euclideanHeat4_measurable a).comp (measurable_const.sub measurable_id)
  have hMem : MemLp (fun y => euclideanHeat4 a (x-y)) 2 (volume : Measure (Coordinates 4)) := by
    apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2
    refine ((gaussianProfile_integrable (n := 4) (mul_pos (by norm_num : (0:ℝ) < 2) hc)).const_mul (B^2)).mono'
      (hM.pow_const 2).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (euclideanHeat4_nonneg _ _) (hGaussEuclid y) 2).trans_eq ?_
    rw [mul_pow,gaussianProfile,← Real.exp_nat_mul,gaussianProfile]
    congr 2
    ring
  let f : EuclideanRealL2 := hMem.toLp _
  exact ⟨f,hMem.coeFn_toLp,tendsto_rareExpandingHeatProfile_L2 hL hs ha x _ f
    (fun n => @rareCenteredUnitHeatVector_coe (L n) (hL₀ n) (s n) (hs₀ n) x) hMem.coeFn_toLp⟩

end FixedMass
