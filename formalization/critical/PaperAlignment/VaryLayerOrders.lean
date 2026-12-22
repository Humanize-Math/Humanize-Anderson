import Critical.ProbabilityComplete
import PaperAlignment.VaryLayerTail

/-! Identification of the strong limit on the original sequence. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass Readout MeasureTheory Filter Topology Modes Bands
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u t m : ℝ} {ν : Law} {x : ℕ → Frame} {c : ℕ → ℝ}

theorem order_lower_eq (h : t ≤ 16) (ho : ∀ᵐ y ∂(ν : Measure Fourier), HasOrder t y) :
    weaken (sub_nonneg.mpr h) (orderLaw t ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [weaken,orderLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (lower_continuous _).measurable (orderSample_measurable _)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ho] with y hy
  ext k
  rw [Function.comp_apply,lower_apply,orderSample_apply hy,← mul_assoc,← Complex.ofReal_mul,
    ← factor_add,sub_add_cancel,raw,← mul_div_assoc,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')]
  rfl

theorem LayerBounds.orders {μ : ℕ → Law} {last : ℕ → ℕ} (b : LayerBounds μ t last)
    (ht : 0 < t) (hd : Tendsto last atTop atTop)
    (ho : ∀ n, ∀ᵐ y ∂(μ n : Measure Fourier), HasOrder t y)
    (hν : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => orderLaw t (μ n)) atTop (𝓝 (orderLaw t ν)) := by
  rcases le_total 16 t with h|h
  · have he (ρ : Law) := orderLaw_compatible (ν:=ρ)
      (μ:=weaken (sub_nonneg.mpr h) ρ) (t:=t) (Or.inr ⟨h,rfl⟩)
    simp_rw [he]
    exact ((weaken_continuous _).tendsto _).comp hν
  letI := levyProkhorov_complete Fourier
  let e := lawHomeo
  let down := weaken (sub_nonneg.mpr h)
  let p := fun n => e.symm (orderLaw t (μ n))
  let weak := fun x => e.symm (down (e x))
  let proj (j : ℕ) (ρ : Law) :=
    ρ.map (project_cont (b.α*scale j) ht.le).measurable.aemeasurable
  let tr := fun j x => e.symm (proj j (e x))
  have hw : Continuous weak :=
    e.symm.continuous.comp ((weaken_continuous _).comp e.continuous)
  have he (n) : weak (p n) = e.symm (μ n) := by
    simp only [weak,p,down,e.apply_symm_apply,order_lower_eq h (ho n)]
  have hp : Tendsto (weak ∘ p) atTop (𝓝 (e.symm ν)) := by
    simp only [Function.comp_def,he]
    exact (e.symm.continuous.tendsto _).comp hν
  have htail : ∀ δ : ℝ, 0 < δ → ∃ j : ℕ, ∀ᶠ n in atTop,
      dist (p n) (tr j (weak (p n))) ≤ δ := by
    intro δ hδ
    obtain ⟨j,hj⟩ := b.tail ht hd ho (δ/3) (by positivity)
    refine ⟨j,?_⟩
    filter_upwards [hj] with n hn
    simp only [he,tr,e.apply_symm_apply]
    change 3 * levyProkhorovDist (orderLaw t (μ n) : Measure Fourier)
      ((μ n : Measure Fourier).map (project (b.α*scale j) ht.le)) ≤ δ
    linarith only [hn]
  have hc (j) : Continuous (proj j) := ProbabilityMeasure.continuous_map (project_cont _ _)
  obtain ⟨y,hy,hy'⟩ := sobolev_upgrade weak hw tr (fun j =>
    e.symm.continuous.comp ((hc j).comp e.continuous)) hp htail
  have hid : orderLaw t ν = e y :=
    orderLaw_compatible (Or.inl ⟨h,e.symm.injective hy⟩)
  rw [hid]
  simpa only [Function.comp_def,p,e.apply_symm_apply] using (e.continuous.tendsto y).comp hy'

end Critical.VaryEndpoint
