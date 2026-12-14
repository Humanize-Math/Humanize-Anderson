import FixedMass.RarePeriodicHeat
import FixedMass.RareHeatTail
import FixedMass.RareHeatSchur

/-! The periodized heat bound outside a ball with compactly supported input. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
variable {L : ℝ}

theorem closedBall_subset_centeredFundamentalCell4 {R : ℝ} (hR : R < L / 2) :
    Metric.closedBall (0 : Coordinates 4) R ⊆ centeredFundamentalCell4 L := by
  intro x hx i _
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  exact ⟨by linarith only [hxR,hi,neg_abs_le (x i),hR],by linarith only [hxR,hi,le_abs_self (x i),hR]⟩

private theorem periodHeat4Real_sub_comm [Fact (0 < L)] (t : ℝ) (x y : Coordinates 4) :
    periodHeat4Real L t (x-y) = periodHeat4Real L t (y-x) := by
  rw [← compactTorusHeat4_projection,← compactTorusHeat4_projection,
    torusProjection4_sub,torusProjection4_sub]
  rw [← neg_sub,compactTorusHeat4_neg]

private theorem rarePeriodicHeatIntegrateCompact (t : ℝ) (f : EuclideanRealL2)
    {E : Set (Coordinates 4)} (hE : MeasurableSet E) (hEC : E ⊆ centeredFundamentalCell4 L)
    (hf : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∉ E → f y = 0) (x : Coordinates 4) :
    (∫ y in centeredFundamentalCell4 L, periodHeat4Real L t (x-y) * f y) =
      ∫ y in E, periodHeat4Real L t (x-y) * f y := by
  let C := centeredFundamentalCell4 L
  let hC : MeasurableSet C := centeredFundamentalCell4_measurable L
  let q (y : Coordinates 4) := periodHeat4Real L t (x-y) * f y
  have hEq : C.indicator q =ᵐ[(volume : Measure (Coordinates 4))] E.indicator q := by
    filter_upwards [hf] with y hy
    by_cases h : y ∈ E
    · rw [indicator_of_mem h, indicator_of_mem (hEC h)]
    · rw [indicator_of_not_mem h]
      by_cases hcy : y ∈ C
      · rw [indicator_of_mem hcy]
        simp only [q,hy h,mul_zero]
      · rw [indicator_of_not_mem hcy]
  rw [← integral_indicator hC,← integral_indicator hE]
  exact integral_congr_ae hEq

variable [Fact (0 < L)]

theorem rareCenteredRealHeat_coe_of_compactSupport {t : ℝ} (ht : 0 < t) (f : EuclideanRealL2)
    {E : Set (Coordinates 4)} (hE : MeasurableSet E) (hEC : E ⊆ centeredFundamentalCell4 L)
    (hf : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∉ E → f y = 0) :
    ⇑(centeredTorusOperator (rareTorusRealHeat (L := L) t ht.le) f) =ᵐ[volume]
      (centeredFundamentalCell4 L).indicator
        (fun x => ∫ y in E, periodHeat4Real L t (x-y) * f y) := by
  have hEq := rarePeriodicHeatIntegrateCompact t f hE hEC hf
  exact (rareCenteredRealHeat_coe ht f).trans (.of_forall fun x => by
    congr 1
    exact funext hEq)

theorem rareCenteredRealHeat_tail_sq {t R a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hR : R < L / 2) (f : EuclideanRealL2)
    (hf : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∉ Metric.closedBall 0 R → f y = 0) :
    let g := centeredTorusOperator (rareTorusRealHeat (L := L) t ht.le) f
    (∫ x in (Metric.closedBall 0 (R + a))ᶜ, g x ^ (2 : ℕ)) ≤
      (4 * Real.exp (-(a ^ 2) / (8 * t))) * ‖f‖ ^ 2 := by
  intro g
  let C := centeredFundamentalCell4 L
  let E := Metric.closedBall (0 : Coordinates 4) R
  let A := Metric.closedBall (0 : Coordinates 4) (R+a)
  let S := C \ A
  let μ : Measure (Coordinates 4) := volume.restrict S
  let ν : Measure (Coordinates 4) := volume.restrict E
  let k (z : Coordinates 4 × Coordinates 4) := periodHeat4Real L t (z.1-z.2)
  let hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  let hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  let hC : MeasurableSet C := centeredFundamentalCell4_measurable L
  let hS : MeasurableSet S := hC.diff hA
  have hEC : E ⊆ C := closedBall_subset_centeredFundamentalCell4 hR
  have hSC : S ⊆ C := diff_subset
  obtain ⟨B,hB,hKernel⟩ := periodHeat4Real_uniform
  have hk : Measurable k := (periodHeat4Real_measurable L t).comp (measurable_fst.sub measurable_snd)
  have hf₂ : Integrable (fun y => f y ^ (2 : ℕ)) :=
    (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable f).aestronglyMeasurable).1 (Lp.memLp f)
  let D := 4 * Real.exp (-(a ^ 2) / (8 * t))
  have hRowInt (x : Coordinates 4) : Integrable (fun y => k (x,y)) ν := by
    have h := (rareCentered_periodHeat_integrable L ht x).mono_set hEC
    exact h.congr (.of_forall fun y => periodHeat4Real_sub_comm t y x)
  have hColInt (y : Coordinates 4) : Integrable (fun x => k (x,y)) μ :=
    (rareCentered_periodHeat_integrable L ht y).mono_set hSC
  have hRow (x : Coordinates 4) : (∫ y, k (x,y) ∂ν) ≤ 1 := by
    change (∫ y in E, periodHeat4Real L t (x-y)) ≤ 1
    simp_rw [periodHeat4Real_sub_comm (L := L) t x]
    refine (integral_mono_measure (Measure.restrict_mono hEC le_rfl) (.of_forall fun y =>
      periodHeat4Real_nonneg _ _ _) (rareCentered_periodHeat_integrable L ht x)).trans_eq ?_
    exact rareCentered_periodHeat_mass L ht x
  have hCol : ∀ᵐ y ∂ν, (∫ x, k (x,y) ∂μ) ≤ D := by
    filter_upwards [ae_restrict_mem hE] with y hy
    exact rareCentered_periodHeat_tail L ht ha (hEC hy)
      (by simpa only [E,Metric.mem_closedBall,dist_zero_right] using hy)
  obtain ⟨_,_,hBound⟩ := integral_sq_apply_kernel_le hk
    (fun z => periodHeat4Real_nonneg _ _ _) (fun z => hKernel (Fact.out : 0 < L) ht (z.1-z.2))
    (show 0 ≤ D by dsimp only [D]; positivity) hRowInt (.of_forall hColInt) hRow hCol
    (Lp.stronglyMeasurable f).measurable (hf₂.restrict (s := E))
  let q (x : Coordinates 4) := ∫ y in E, periodHeat4Real L t (x-y) * f y
  have hg : ⇑g =ᵐ[(volume : Measure (Coordinates 4))] C.indicator q :=
    rareCenteredRealHeat_coe_of_compactSupport ht f hE hEC hf
  have hTest : (∫ x in Aᶜ, g x ^ (2 : ℕ)) = ∫ x in S, q x ^ (2 : ℕ) := by
    rw [← integral_indicator hA.compl,← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_not_mem (show x ∉ Aᶜ from not_not.mpr hxA),
        indicator_of_not_mem (show x ∉ S from fun h => h.2 hxA)]
    · rw [indicator_of_mem (show x ∈ Aᶜ from hxA)]
      by_cases hxC : x ∈ C
      · rw [indicator_of_mem (show x ∈ S from ⟨hxC,hxA⟩)]
        change g x ^ (2 : ℕ) = q x ^ (2 : ℕ)
        rw [hx,indicator_of_mem hxC]
      · rw [indicator_of_not_mem (show x ∉ S from fun h => hxC h.1)]
        change g x ^ (2 : ℕ) = 0
        rw [hx,indicator_of_not_mem hxC,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [hTest]
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp only [D]; positivity))
  rw [← rareL2_integral_sq]
  exact integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _) hf₂

end FixedMass
