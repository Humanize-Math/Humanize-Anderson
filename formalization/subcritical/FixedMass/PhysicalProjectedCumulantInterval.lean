import FixedMass.PhysicalUniformCumulantBound
import FixedMass.PhysicalCumulantClosedIntervalNorm
import FixedMass.ProjectedCumulantDuhamel
import FixedMass.CumulantNormTimeIntegral

/-! The projected relative cumulant on a screened interval, using its
actual final-smoothed generator and the diagonal heat profile. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem physicalProjectedCumulant_add_integral_norm_le
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ R t a b M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hR : 0 < R) (ht : 0 < t) (hab : a ≤ b)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (U : Ω → UnitTorusOperator)
    (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D))
    {n : ℕ} (e : I × Bool ≃ Fin (n+1)) (p : ℤ) :
    let F (s : ℝ) := physicalRelativeCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U s) e
    let G (s : ℝ) (x : Fin n → UnitTorus) := physicalFrozenCumulantGenerator P hm hr ht U (Fin.cons 0 x ∘ e) s
    let N (R' : (Fin n → UnitTorus) → ℂ) := scaledCumulantNorm p R (removeCumulantDiagonal t R')
    IntegrableOn (fun s ↦ N (G s)) (Ioc a b) ∧
      N (F b) ≤ N (F a) + ∫ s in Ioc a b, N (G s) := by
  intro F G N
  let Z := Fin n → UnitTorus
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by
    change (volume : Measure ℝ).restrict (Ioc a b) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let ρ (s : ℝ) : Icc a b := ⟨max a (min b s),le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hρ : Measurable ρ :=
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _).measurable
  have hρEq (s : ℝ) (hs : s ∈ Ioc a b) : (ρ s).1 = s := by
    change max a (min b s) = s
    rw [min_eq_right hs.2,max_eq_right hs.1.le]
  have hScale (s : ℝ) (hs : s ∈ Icc a b) :
      (∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s)) ∧
      (∀ ω, ‖ordinaryEffectivePath hm r₀ U s ω‖ ≤ D) ∧ ‖cutoffHeatLog m hr s‖ ≤ D := by
    obtain ⟨d,hd,hI,hV,hH⟩ := hLocal s hs
    exact ⟨hI s (Metric.mem_ball_self hd),hV s (Metric.mem_ball_self hd),hH s (Metric.mem_ball_self hd)⟩
  have hVm (s : ℝ) (hs : s ∈ Icc a b) (f : UnitTorusL2) :
      Measurable (fun ω ↦ ordinaryEffectivePath hm r₀ U s ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hScale s hs).1 f
  let Y (s : ℝ) (x : Z) := G (ρ s).1 x
  have hXm : Measurable (fun x : Z ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 x ∘ e) := by
    apply measurable_pi_lambda
    intro i
    change Measurable (fun x : Z ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 x (e i))
    cases h : e i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_const
    | succ j => simp only [Fin.cons_succ]; exact measurable_pi_apply j
  have hY : Measurable (uncurry Y) := by
    have hh := measurable_physicalFrozenCumulantGenerator_closedInterval (I := I) P hm hr ht hM U hU hApply
      (fun s hs ↦ (hScale s hs).1)
    change Measurable ((fun z : Icc a b × (I × Bool → UnitTorus) ↦
      physicalFrozenCumulantGenerator P hm hr ht U z.2 z.1.1) ∘
        (fun z : ℝ × Z ↦ (ρ z.1,Fin.cons (α := fun _ ↦ UnitTorus) 0 z.2 ∘ e)))
    exact hh.comp ((hρ.comp measurable_fst).prodMk (hXm.comp measurable_snd))
  obtain ⟨C,hC,hCb⟩ := exists_physicalGenerator_uniform_bound I ht hD
  have hYb (s : ℝ) (x : Z) : ‖Y s x‖ ≤ C := by
    dsimp only [Y,G]
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    exact @hCb Ω _ P _ (ordinaryEffectivePath hm r₀ U (ρ s).1) (cutoffHeatLog m hr (ρ s).1)
      (hScale _ (ρ s).2).2.2 (hVm _ (ρ s).2) (hScale _ (ρ s).2).2.1 _
  have hYi : Integrable (uncurry Y) (ν.prod volume) :=
    (integrable_const C).mono' hY.aestronglyMeasurable (.of_forall fun z ↦ hYb z.1 z.2)
  have hYx (x : Z) : Integrable (fun s ↦ Y s x) ν :=
    (integrable_const C).mono' (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s ↦ hYb s x)
  obtain ⟨hF,E,hFb⟩ := physicalRelativeCumulant_measurable_bounded P ht hD
    (fun _ : I ↦ ordinaryEffectivePath hm r₀ U a) e
    (fun _ ↦ hVm a ⟨le_rfl,hab⟩) (fun _ ↦ (hScale a ⟨le_rfl,hab⟩).2.1)
  have hFI : Integrable (F a) := (integrable_const E).mono' hF.aestronglyMeasurable (.of_forall hFb)
  have hEq (x : Z) : F b x = F a x + ∫ s, Y s x ∂ν := by
    have hh := physicalHeatCumulant_sub_eq_integral_frozenGenerator P hm hr ht hab hM hD U hU hApply hLocal
      (Fin.cons 0 x ∘ e)
    change F b x-F a x = ∫ s in a..b, G s x at hh
    rw [intervalIntegral.integral_of_le hab] at hh
    have hx : (∫ s,Y s x ∂ν) = ∫ s,G s x ∂ν :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (fun u ↦ G u x) (hρEq s hs)
    rw [hx]
    linear_combination hh
  let κ (x : Z) : ℂ := compactDiagonalProfile4 1 t x
  have hκ : Integrable κ := (compactDiagonalProfile4_integrable_mass 1 ht).1.ofReal
  let E (s : ℝ) (x : Z) := removeCumulantDiagonal t (Y s) x
  have hMass : Integrable (fun s ↦ ∫ z,Y s z) ν := hYi.integral_prod_left
  have hEi : Integrable (uncurry E) (ν.prod volume) := hYi.sub (hMass.mul_prod hκ)
  have hFProj : Integrable (removeCumulantDiagonal t (F a)) :=
    hFI.sub (hκ.const_mul (∫ x,F a x))
  have hP := removeCumulantDiagonal_add_integral ν t (F a) (F b) Y hFI hYi hYx hEq
  have hGN : (fun s ↦ N (Y s)) =ᵐ[ν] fun s ↦ N (G s) :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun s hs ↦
      congrArg (fun u ↦ N (G u)) (hρEq s hs)
  refine ⟨(integrable_scaledCumulantNorm_param ν hR p E hEi).congr hGN,?_⟩
  have hN := scaledCumulantNorm_add_integral_le ν hR p (removeCumulantDiagonal t (F a))
    (removeCumulantDiagonal t (F b)) E hFProj hEi hP
  refine hN.trans_eq (congrArg (N (F a) + ·) ?_)
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (fun u ↦ N (G u)) (hρEq s hs)

end FixedMass

