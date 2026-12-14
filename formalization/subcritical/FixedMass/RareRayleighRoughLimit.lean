import FixedMass.RareCenteredPhysicalKernelLimit
import FixedMass.RareCenteredPhysicalSquare
import FixedMass.RareRoughKernelWeightLimit
import FixedMass.RareRoughPolyLattice
import FixedMass.RareRayleighInverseSubsequence

/-! The limiting rough cell bound on the same normalized rare sequence as
the selected inverse and inverse-square limits. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology InnerProductSpace ComplexConjugate BigOperators

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem heatKernel_congr_time {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t = s)
    (V : UnitTorusOperator) (z : UnitTorus × UnitTorus) :
    physicalHeatSmoothedKernel ht V z = physicalHeatSmoothedKernel hs V z := by subst s; rfl

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_tendsto_roughEnvelope_on_selected_inverse_kernel (d : RareRayleighScales)
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → UnitTorusOperator) (j : ℕ)
    (hU : ∀ n f g, ⟪U j n f,g⟫_ℂ = ⟪f,U j n g⟫_ℂ)
    (hReal : ∀ n f, unitTorusL2Conjugation (U j n f) = U j n (unitTorusL2Conjugation f))
    (hGap : ∀ n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    (R R₂ : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hR : ∀ f g, Tendsto (fun n => ⟪f,d.centeredInverse hm U j n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ))
    (hR₂ : ∀ f g, Tendsto (fun n => ⟪f,(d.centeredInverse hm U j n*d.centeredInverse hm U j n) g⟫_ℝ)
      atTop (𝓝 ⟪f,R₂ g⟫_ℝ)) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let V (n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (U j n)
    ∃ K : Coordinates 4 → Coordinates 4 → ℂ, ∀ x y,
      Tendsto (fun n => (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos (hρ n)))
        (V n) (rareRoughCellProjection (r n) 0 x,rareRoughCellProjection (r n) 0 y)) atTop (𝓝 (K x y)) ∧
      Tendsto (fun n => physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
        (V n) (rareRoughCellProjection (r n) 0 x) (rareRoughCellProjection (r n) 0 y))
        atTop (𝓝 ((d.η j)^6*(1+dist x y/d.η j)^16*‖K x y‖)) := by
  intro r ρ hρ V
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (d.hL₀ n).out
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp d.hL
  have hRel : Tendsto (fun n => ρ n/r n) atTop (𝓝 (d.η j)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (d.hs j)
    rw [Real.sqrt_sq (d.hη₀ j).le] at h
    refine h.congr' (.of_forall fun n => ?_)
    change Real.sqrt ((d.L n)^2*d.τ j n) = Real.sqrt (d.τ j n)/(d.L n)⁻¹
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (d.hL₀ n).out.le,div_inv_eq_mul,mul_comm]
  let s (n : ℕ) := α*d.s j n
  have hs₀ (n : ℕ) : 0 < s n := mul_pos hα (d.s_pos j n)
  have hs : Tendsto s atTop (𝓝 (α*(d.η j)^2)) := (d.hs j).const_mul α
  have hInv (n : ℕ) : IsUnit (1 - U j n * cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) :=
    screenedFactor_isUnit_of_positive_gap hm (d.hτ₀ j n) (div_pos hδ (d.hτ₀ j n)) _ (hU n) (hGap n)
  let A (n : ℕ) := d.centeredInverse hm U j n
  let B := ((d.η j)^2+1)/δ
  have hA : ∀ᶠ n in atTop, ‖A n‖ ≤ B := by
    filter_upwards [(d.hs j).eventually (Iio_mem_nhds (lt_add_one _))] with n hn
    exact (d.centeredInverse_norm_le hm hδ U j n (hU n) (hGap n)).trans (div_le_div_of_nonneg_right hn.le hδ.le)
  have hB (n : ℕ) : @rareCenteredRealize (d.L n) (d.hL₀ n) (d.periodInverse hm U j n * d.periodInverse hm U j n) =
      A n*A n := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    exact rareCenteredRealize_scaled_screenedInverse_square (d.L n) hm (d.hτ₀ j n) (U j n) (hInv n) (hReal n)
  have hA₂ : ∀ᶠ n in atTop,
      ‖@rareCenteredRealize (d.L n) (d.hL₀ n) (d.periodInverse hm U j n * d.periodInverse hm U j n)‖ ≤ B^2 := by
    filter_upwards [hA] with n hn
    rw [hB n,pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul hn hn (norm_nonneg _) (by positivity))
  have hR₂' (f g : EuclideanRealL2) :
      Tendsto (fun n => ⟪f,(@rareCenteredRealize (d.L n) (d.hL₀ n)
        (d.periodInverse hm U j n * d.periodInverse hm U j n)) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ g⟫_ℝ) :=
    (hR₂ f g).congr' (.of_forall fun n => by
      change ⟪f,(A n*A n) g⟫_ℝ = ⟪f,(@rareCenteredRealize (d.L n) (d.hL₀ n)
        (d.periodInverse hm U j n * d.periodInverse hm U j n)) g⟫_ℝ
      rw [hB n])
  obtain ⟨v,_,hKernel⟩ := exists_tendsto_rareCentered_physicalEffectiveKernels d.L (d.τ j) s d.hL₀
    (d.hτ₀ j) hs₀ hm (sq_pos_of_pos (d.hη₀ j)) (mul_pos hα (sq_pos_of_pos (d.hη₀ j))) d.hL (d.hs j) hs
    (U j) hInv hU hReal R R₂ hA hA₂ hR hR₂'

  refine ⟨v,fun x y => ?_⟩
  have hv : Tendsto (fun n => (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos (hρ n)))
      (V n) (rareRoughCellProjection (r n) 0 x,rareRoughCellProjection (r n) 0 y)) atTop (𝓝 (v x y)) := by
    refine ((hKernel x y).1).congr' (.of_forall fun n => ?_)
    have hTime : (r n)^2*s n = α*(ρ n)^2 := by
      rw [show (ρ n)^2 = d.τ j n from Real.sq_sqrt (d.hτ₀ j n).le]
      dsimp only [s,r,RareRayleighScales.s]
      field_simp [(d.hL₀ n).out.ne'] <;> ring
    simp only [rareRoughCellProjection,zero_add]
    rw [heatKernel_congr_time _ _ hTime]
  exact ⟨hv,tendsto_physicalRoughKernelEnvelope_of_scaledKernel hα (d.hη₀ j) r ρ hr hρ hr₀ hRel
    (fun _ => 0) V x y (v x y) hv⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_tendsto_roughEnvelope_on_selected_inverse (d : RareRayleighScales)
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → UnitTorusOperator) (j : ℕ)
    (hU : ∀ n f g, ⟪U j n f,g⟫_ℂ = ⟪f,U j n g⟫_ℂ)
    (hReal : ∀ n f, unitTorusL2Conjugation (U j n f) = U j n (unitTorusL2Conjugation f))
    (hGap : ∀ n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    (R R₂ : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hR : ∀ f g, Tendsto (fun n => ⟪f,d.centeredInverse hm U j n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ))
    (hR₂ : ∀ f g, Tendsto (fun n => ⟪f,(d.centeredInverse hm U j n*d.centeredInverse hm U j n) g⟫_ℝ)
      atTop (𝓝 ⟪f,R₂ g⟫_ℝ)) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let V (n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (U j n)
    ∃ F : Coordinates 4 → Coordinates 4 → ℝ, ∀ x y,
      Tendsto (fun n => physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
        (V n) (rareRoughCellProjection (r n) 0 x) (rareRoughCellProjection (r n) 0 y))
        atTop (𝓝 (F x y)) := by
  intro r ρ hρ V
  obtain ⟨K,hK⟩ := d.exists_tendsto_roughEnvelope_on_selected_inverse_kernel hm hδ hα U j hU hReal hGap R R₂ hR hR₂
  exact ⟨fun x y ↦ (d.η j)^6*(1+dist x y/d.η j)^16*‖K x y‖,fun x y ↦ (hK x y).2⟩

end RareRayleighScales
end FixedMass
