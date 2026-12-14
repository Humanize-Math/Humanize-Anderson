import FixedMass.RareMarkedParallelRegion
import FixedMass.RareProfilePhysicalPassage

/-! Polarization and the varying amplitude give the individual
marked addition term in the weak equation. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem rare_polarization_integral (u v : EuclideanRealL2) (E : Set (Coordinates 4)) :
    ((∫ x in E,(u+v) x ^ (2 : ℕ)) - ∫ x in E,(u-v) x ^ (2 : ℕ)) / 4 =
      ∫ x in E,u x*v x := by
  have hIAdd := (rareEuclideanL2_integrable_sq (u+v)).integrableOn (s := E)
  have hISub := (rareEuclideanL2_integrable_sq (u-v)).integrableOn (s := E)
  rw [← integral_sub hIAdd hISub,div_eq_mul_inv,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u v),ae_restrict_of_ae (Lp.coeFn_sub u v)]
    with x hAdd hSub
  change (((u+v) x)^2-((u-v) x)^2)*(4 : ℝ)⁻¹ = u x*v x
  rw [hAdd,hSub,Pi.add_apply,Pi.sub_apply]
  ring

theorem tendsto_rareMarkedParallelRegion_mul
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (hA : Tendsto (fun n => hausdorffDist (A n : Set (Coordinates 4)) A₀) atTop (𝓝 0))
    (r : ℕ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr : Tendsto r atTop (𝓝 r₀))
    (W : ℕ × ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (u v : EuclideanRealL2) (μ : ℝ)
    (hMarked : ∀ (f : EuclideanRealL2) (χ : Coordinates 4 → ℝ) (C : ℝ≥0),
      LipschitzWith C χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) → (∀ x, χ x ≤ 1) →
      Tendsto (fun p => ∫ x, χ x*(W p f x)^2) rareIteratedLimit (𝓝 (μ*(∫ x, χ x*(f x)^2)))) :
    Tendsto (fun p => ∫ x in rareAddedRegion (A p.2 : Set (Coordinates 4)) (r p.2), W p u x*W p v x)
      rareIteratedLimit (𝓝 (μ*(∫ x in rareAddedRegion (A₀ : Set (Coordinates 4)) r₀,u x*v x))) := by
  let E (p : ℕ × ℕ) := rareAddedRegion (A p.2 : Set (Coordinates 4)) (r p.2)
  let E₀ := rareAddedRegion (A₀ : Set (Coordinates 4)) r₀
  let UAdd (p : ℕ × ℕ) := W p (u+v)
  let USub (p : ℕ × ℕ) := W p (u-v)
  have hAdd := tendsto_rareMarkedParallelRegion_sq A A₀ hA r hr₀ hr UAdd (u+v) μ (hMarked (u+v))
  have hSub := tendsto_rareMarkedParallelRegion_sq A A₀ hA r hr₀ hr USub (u-v) μ (hMarked (u-v))
  have h := (hAdd.sub hSub).div_const 4
  have hLimit : (μ*(∫ x in E₀,(u+v) x ^ (2 : ℕ))-μ*(∫ x in E₀,(u-v) x ^ (2 : ℕ)))/4 =
      μ*(∫ x in E₀,u x*v x) := by
    rw [← mul_sub,mul_div_assoc,rare_polarization_integral]
  change Tendsto _ _ (𝓝 ((μ*(∫ x in E₀,(u+v) x ^ (2 : ℕ))-μ*(∫ x in E₀,(u-v) x ^ (2 : ℕ)))/4)) at h
  rw [hLimit] at h
  refine h.congr' (.of_forall fun p => ?_)
  change ((∫ x in E p,UAdd p x ^ (2 : ℕ)) - ∫ x in E p,USub p x ^ (2 : ℕ))/4 =
      ∫ x in E p,W p u x*W p v x
  rw [show UAdd p = W p u+W p v from map_add (W p) u v,
    show USub p = W p u-W p v from map_sub (W p) u v]
  exact rare_polarization_integral _ _ _

theorem tendsto_rareMarkedAddedPotential_mul
    (A : ℕ → NonemptyCompacts (Coordinates 4)) (A₀ : NonemptyCompacts (Coordinates 4))
    (hA : Tendsto (fun n => hausdorffDist (A n : Set (Coordinates 4)) A₀) atTop (𝓝 0))
    (η : ℕ → ℝ) {η₀ B : ℝ} (hη₀ : 0 < η₀) (hB : 0 < B) (hη : Tendsto η atTop (𝓝 η₀))
    (W : ℕ × ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (u v : EuclideanRealL2) (μ : ℝ)
    (hMarked : ∀ (f : EuclideanRealL2) (χ : Coordinates 4 → ℝ) (C : ℝ≥0),
      LipschitzWith C χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) → (∀ x, χ x ≤ 1) →
      Tendsto (fun p => ∫ x, χ x*(W p f x)^2) rareIteratedLimit (𝓝 (μ*(∫ x, χ x*(f x)^2)))) :
    Tendsto (fun p => ∫ x, rareAddedPotential (A p.2 : Set (Coordinates 4)) (η p.2) B x*(W p u x*W p v x))
      rareIteratedLimit (𝓝 (μ*(∫ x, rareAddedPotential (A₀ : Set (Coordinates 4)) η₀ B x*(u x*v x)))) := by
  let r (n : ℕ) := 2*B*η n
  let r₀ := 2*B*η₀
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr : Tendsto r atTop (𝓝 r₀) := hη.const_mul (2*B)
  let g (n : ℕ) := 2*(η n)⁻¹ ^ (2 : ℕ)
  let g₀ := 2*η₀⁻¹ ^ (2 : ℕ)
  have hg : Tendsto g atTop (𝓝 g₀) := ((hη.inv₀ hη₀.ne').pow 2).const_mul 2
  have hG : Tendsto (fun p : ℕ × ℕ => g p.2) rareIteratedLimit (𝓝 g₀) :=
    tendsto_rareIterated_of_two_limits (a := fun _ n => g n) (b := fun _ => g₀) (fun _ => hg) tendsto_const_nhds
  have h := hG.mul (tendsto_rareMarkedParallelRegion_mul A A₀ hA r hr₀ hr W u v μ hMarked)
  have hIntegral (A' : Set (Coordinates 4)) (t : ℝ) (f : Coordinates 4 → ℝ) :
      2*t⁻¹ ^ (2 : ℕ) * (∫ x in rareAddedRegion A' (2*B*t), f x) =
        ∫ x, rareAddedPotential A' t B x*f x := by
    rw [← integral_const_mul,← integral_indicator (rareAddedRegion_measurable _ _)]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change (rareAddedRegion A' (2*B*t)).indicator (fun z => 2*t⁻¹ ^ (2 : ℕ)*f z) x =
      rareAddedPotential A' t B x*f x
    by_cases hx : x ∈ rareAddedRegion A' (2*B*t)
    · rw [indicator_of_mem hx,rareAddedPotential,indicator_of_mem hx]
    · rw [indicator_of_not_mem hx,rareAddedPotential,indicator_of_not_mem hx,zero_mul]
  change Tendsto _ _ (𝓝 (g₀*(μ*(∫ x in rareAddedRegion (A₀ : Set (Coordinates 4)) r₀,u x*v x)))) at h
  rw [mul_left_comm g₀ μ,hIntegral (A₀ : Set (Coordinates 4)) η₀ (fun x => u x*v x)] at h
  exact h.congr' (.of_forall fun p => hIntegral (A p.2 : Set (Coordinates 4)) (η p.2)
    (fun x => W p u x*W p v x))

theorem tendsto_rareAddedPotential_empty_selected (A : ℕ → Set (Coordinates 4))
    (hA : ∀ᶠ n in atTop, A n = ∅) (η : ℕ → ℝ) (B : ℝ)
    (f : ℕ × ℕ → Coordinates 4 → ℝ) :
    Tendsto (fun p => ∫ x,rareAddedPotential (A p.2) (η p.2) B x*f p x)
      rareIteratedLimit (𝓝 0) := by
  have h : ∀ᶠ p : ℕ × ℕ in rareIteratedLimit, A p.2 = ∅ :=
    Filter.eventually_curry_iff.2 (.of_forall fun _ => hA)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with p hp
  simp [hp]

end FixedMass
