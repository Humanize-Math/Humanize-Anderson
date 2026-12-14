import FixedMass.PhysicalCountertermMeanPieces
import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalCumulantClock

/-! Continuity of the actual shooting pieces on their closed rectangles. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalMeanPieceContinuityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem physicalScreeningGapAt_raw_ae_of_valid (L m : ℝ) (hm : 0 < m)
    {n : ℕ} (q : Fin n → ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {r δ : ℝ} (hr : 0 < r)
    (hGap : ∀ p, physicalScreeningGapAt m hm hr δ
      ((physicalScreeningValidOnProduct hm U q).operator p)) :
    ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      physicalScreeningGapAt m hm hr δ ((physicalScreeningOnProduct m hm U q).operator p) := by
  filter_upwards [ae_validScreeningSample_eq P L q] with p hp
  have h := hGap p
  rwa [physicalScreeningValidOnProduct_operator,hp,id_eq] at h

set_option maxHeartbeats 1300000 in
theorem physicalNormalizedMean_continuousOn_of_entry_gap (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (f : UnitTorusL2)
    {cMin cMax a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hRatio : (Real.exp b*r₀)^2 ≤ (1+δ/2)*(Real.exp a*r₀)^2)
    (hEntry : ∀ C ∈ Icc cMin cMax, ∀ p,
      physicalScreeningGapAt m hm (mul_pos (Real.exp_pos a) hr₀) (3*δ)
        ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ) q).operator p)) :
    ContinuousOn (physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f)
      (Icc cMin cMax ×ˢ Icc a b) := by
  intro x hx
  let r (s : ℝ) := Real.exp s*r₀
  have hr (s : ℝ) : 0 < r s := mul_pos (Real.exp_pos s) hr₀
  have hMon : Monotone r := fun _ _ h ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hr₀.le
  have hc : 0 < δ/(r b)^2 := div_pos hδ (sq_pos_of_pos (hr b))
  apply continuousWithinAt_physicalNormalizedMean L m hm hr₀ hB strength ε ξ hξ q f _ x hx hc
  filter_upwards [self_mem_nhdsWithin] with y hy
  let U := clampedScreeningInitial hB strength ε y.1 ξ hξ
  let Z := physicalScreeningValidOnProduct hm U q
  have hG (p : Ω × (Fin n → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm (hr y.2) δ (Z.operator p) :=
    physicalScreeningGapAt_between hm (hr a) (hr y.2) hδ (hMon hy.2.1)
      ((pow_le_pow_left₀ (hr y.2).le (hMon hy.2.2) 2).trans hRatio) _ (hEntry y.1 hy.1 p)
  filter_upwards [physicalScreeningGapAt_raw_ae_of_valid (P := P) L m hm q U (hr y.2) hG] with p hp
  intro u
  have hTime : cutoffTime r₀ y.2 = (r y.2)^2 := cutoffTime_eq_clockRadius_sq r₀ y.2
  have hOp {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (he : t = t') (A : UnitTorusOperator) :
      screenedOperator m t hm ht A = screenedOperator m t' hm ht' A := by
    subst t'
    rfl
  rw [hOp (cutoffTime_pos hr₀ y.2) (pow_pos (hr y.2) 2) hTime]
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos (hr y.2))
      (pow_le_pow_left₀ (hr y.2).le (hMon hy.2.2) 2)) (sq_nonneg _)).trans (hp u)

private theorem physicalScreeningGapAt_interpolate {m r δ v : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hv : v ∈ Icc (0:ℝ) 1) (A B : UnitTorusOperator)
    (hA : physicalScreeningGapAt m hm hr δ A) (hB : physicalScreeningGapAt m hm hr δ B) :
    physicalScreeningGapAt m hm hr δ (A-(v:ℂ) • (A-B)) := by
  intro u
  let x := (u : UnitTorusL2)
  let τ := r^2
  let hτ := pow_pos hr 2
  let Q := regularizedFree m τ hm hτ u
  have hForm : screenedOperator m τ hm hτ (A-(v:ℂ) • (A-B)) u =
      ((1-v : ℝ):ℂ) • screenedOperator m τ hm hτ A u +
        (v:ℂ) • screenedOperator m τ hm hτ B u := by
    change Q-(A-(v:ℂ) • (A-B)) x = _ • (Q-A x)+(v:ℂ) • (Q-B x)
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,Complex.ofReal_sub,
      Complex.ofReal_one,sub_smul,smul_sub,one_smul]
    abel
  have hAf := mul_le_mul_of_nonneg_left (hA u) (sub_nonneg.mpr hv.2)
  have hBf := mul_le_mul_of_nonneg_left (hB u) hv.1
  change (δ/r^2)*‖x‖^2 ≤ (⟪x,screenedOperator m τ hm hτ (A-(v:ℂ) • (A-B)) u⟫_ℂ).re
  rw [hForm,inner_add_right,Complex.add_re,inner_smul_right,inner_smul_right,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith only [hAf,hBf]

set_option maxHeartbeats 1300000 in
theorem physicalInsertedMeanPath_gap_ae_of_endpoint_gaps (L m : ℝ) (hm : 0 < m)
    {n : ℕ} (q : Fin (n+1) → ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {δ v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hPre : ∀ p, physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos δ
      ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castSucc)).operator p))
    (hPost : ∀ p, physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos δ
      ((physicalScreeningValidOnProduct hm U q).operator p)) :
    let b := q (Fin.last n)
    let pre := (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex
      (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)
    let post := physicalScreeningOnProduct m hm U q
    ∀ᵐ p ∂physicalScreeningProductLaw P L q, physicalScreeningGapAt m hm b.radius_pos δ
      ((pre.subtractScaled (pre.subtractScaled post 1) v).operator p) := by
  intro b pre post
  let μ := physicalScreeningProductLaw P L q
  let μ₀ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
  let ν := poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L)
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  have hAE : ∀ᵐ p ∂μ₀, physicalScreeningGapAt m hm b.radius_pos δ (V.operator p) :=
    physicalScreeningGapAt_raw_ae_of_valid L m hm (q ∘ Fin.castSucc) U b.radius_pos hPre
  have hPostAE : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm b.radius_pos δ (post.operator p) :=
    physicalScreeningGapAt_raw_ae_of_valid L m hm q U b.radius_pos hPost
  have hF : MeasurePreserving Prod.fst (μ₀.prod ν) μ₀ := by
    refine ⟨measurable_fst,?_⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hQ : MeasurePreserving (Prod.fst ∘ screeningLastView) μ μ₀ :=
    hF.comp (measurePreserving_screeningLastView P L q)
  have hLift : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm b.radius_pos δ (pre.operator p) :=
    hQ.quasiMeasurePreserving.ae hAE
  filter_upwards [hLift,hPostAE] with p hp₀ hp₁
  rw [ScreeningPotentialSection.subtractScaled_operator,ScreeningPotentialSection.subtractScaled_operator,one_smul]
  exact physicalScreeningGapAt_interpolate hm b.radius_pos hv _ _ hp₀ hp₁

theorem physicalInsertedMeanPath_continuousOn_of_endpoint_gaps (L m : ℝ) (hm : 0 < m)
    {n : ℕ} (q : Fin (n+1) → ScreeningRadius) (f : UnitTorusL2)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {cMin cMax δ : ℝ} (hδ : 0 < δ)
    (hPre : ∀ C ∈ Icc cMin cMax, ∀ p,
      physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos δ
        ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ)
          (q ∘ Fin.castSucc)).operator p))
    (hPost : ∀ C ∈ Icc cMin cMax, ∀ p,
      physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos δ
        ((physicalScreeningValidOnProduct hm (clampedScreeningInitial hB strength ε C ξ hξ)
          q).operator p)) :
    ContinuousOn (physicalInsertedMeanPath P L m hm q
      (fun C ↦ clampedScreeningInitial hB strength ε C ξ hξ) f) (Icc cMin cMax ×ˢ Icc (0:ℝ) 1) := by
  intro x hx
  let b := q (Fin.last n)
  have hc : 0 < δ/b.radius^2 := div_pos hδ (sq_pos_of_pos b.radius_pos)
  refine continuousWithinAt_physicalInsertedMeanPath P L m hm q f _ x hx hB strength ε ξ hξ hc ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact physicalInsertedMeanPath_gap_ae_of_endpoint_gaps (P := P) L m hm q
    (clampedScreeningInitial hB strength ε y.1 ξ hξ) hy.2 (hPre y.1 hy.1) (hPost y.1 hy.1)

end FixedMass
