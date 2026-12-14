import FixedMass.PhysicalNonlinearPointRemainder
import FixedMass.NonlinearLocalizedPointLimits

/-! The joint linear and nonlinear decomposition on the original noisy
configuration retains its probability bound after inserting the rough-norm weight. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem eventually_measure_physicalWeightedPoint_remainder_le_of_split
    {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (L z R θ : I → ℝ) (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
    (hR : ∀ i, 0 < R i) (hθ : ∀ i, 0 < θ i)
    {B A strength : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hstrength : 0 < strength)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hScale : ∀ᶠ i in l, roughThreshold strength (L i) k₀ ≤ z i)
    (p k : ℕ) (u v a b : I → ℝ)
    (hError : ∀ᶠ i in l, u i+v i ≤ A*z i*((1+Real.log (L i))^p/Real.sqrt (L i)+
      z i*(1+|Real.log (z i)|)^k))
    (Vmid Vend : ∀ i, Ω i → UnitTorusOperator)
    (X : ∀ i, UnitTorus → UnitTorus → Ω i → ℝ) :
    let F (i : I) (x y : UnitTorus) :=
      let hτ : 0 < θ i/2 := div_pos (hθ i) (by norm_num)
      physicalMixedHeatTensorFunctional (fun _ : Unit ↦ (R i)^6)
        (fun _ ↦ unitTorusRealHeatBump hτ x) (fun _ ↦ unitTorusRealHeatBump hτ y)
        (fun _ ↦ θ i/2) (fun _ ↦ θ i/2) (fun _ ↦ hτ.le) (fun _ ↦ hτ.le)
    let M (i : I) (x y : UnitTorus) (ω : Ω i) :=
      (R i)^6*(physicalHeatSmoothedKernel (hθ i) (Vmid i ω) (x,y)).re
    let Y (i : I) (x y : UnitTorus) (ω : Ω i) :=
      (R i)^6*(physicalHeatSmoothedKernel (hθ i) (Vend i ω) (x,y)).re
    let w (i : I) (x y : UnitTorus) := (1+dist x y/R i)^16
    (∀ᶠ i in l, ∀ x y, (μ i).real {ω | u i < |centeredKernelStatistic (μ i) (F i x y ∘ Vmid i) ω-X i x y ω|} ≤ a i) →
    (∀ᶠ i in l, ∀ x y, (μ i).real {ω | v i <
      |centeredKernelStatistic (μ i) (Y i x y) ω-centeredKernelStatistic (μ i) (M i x y) ω|} ≤ b i) →
    ∀ᶠ i in l, ∀ x y, dist x y/R i ≤ B*(1+|Real.log (z i)|) →
      (μ i).real {ω | z i/4 < |centeredKernelStatistic (μ i) (fun ω' ↦ w i x y*Y i x y ω') ω-
        w i x y*X i x y ω|} ≤ a i+b i := by
  intro F M Y w hEarly hLate
  let d (i : I) := B*(1+|Real.log (z i)|)
  let E (i : I) := (1+Real.log (L i))^p/Real.sqrt (L i)+z i*(1+|Real.log (z i)|)^k
  have hD (i : I) : 0 ≤ d i := by dsimp only [d]; positivity
  have hLim := (tendsto_weighted_smallThreshold_nonlinear_remainder L z d hL hz hB hstrength hk₀ hScale
    (Eventually.of_forall (fun i ↦ ⟨hD i,le_rfl⟩)) p k).const_mul A
  rw [mul_zero] at hLim
  filter_upwards [hLim.eventually (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),hEarly,hLate,hError,
    hL.eventually_ge_atTop (1:ℝ),hz self_mem_nhdsWithin] with i hiLim hiE hiT hiErr hiL hiz
  intro x y hSep
  have hzi : 0 < z i := hiz
  have hD₀ : 0 ≤ dist x y/R i := div_nonneg dist_nonneg (hR i).le
  have hW : 0 < w i x y := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one hD₀) 16
  have hE₀ : 0 ≤ E i := by dsimp only [E]; have := Real.log_nonneg hiL; positivity
  have hBound : w i x y*(u i+v i) ≤ z i/4 := by
    have hW' : w i x y ≤ (1+d i)^16 := pow_le_pow_left₀ (add_nonneg zero_le_one hD₀)
      (add_le_add_left hSep 1) 16
    calc
      _ ≤ w i x y*(A*z i*E i) := mul_le_mul_of_nonneg_left hiErr hW.le
      _ ≤ (1+d i)^16*(A*z i*E i) :=
        mul_le_mul_of_nonneg_right hW' (by positivity)
      _ = z i*(A*((1+d i)^16*E i)) := by
        generalize (1+d i)^16 = w₀
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hiLim.le hzi.le).trans_eq (by ring)
  have hSplit := measure_physicalNonlinearPointRemainder_le_of_split (μ i) (hθ i) (Vmid i) (Vend i) (R i) x y
    (X i x y) (u i) (v i) (a i) (b i) (hiE x y) (hiT x y)
  refine (measureReal_mono ?_).trans hSplit
  intro ω hω
  change z i/4 < |centeredKernelStatistic (μ i) (fun ω' ↦ w i x y*Y i x y ω') ω-
    w i x y*X i x y ω| at hω
  change u i+v i < |centeredKernelStatistic (μ i) (Y i x y) ω-X i x y ω|
  have hEq : centeredKernelStatistic (μ i) (fun ω' ↦ w i x y*Y i x y ω') ω-
      w i x y*X i x y ω = w i x y*(centeredKernelStatistic (μ i) (Y i x y) ω-X i x y ω) := by
    rw [centeredKernelStatistic,centeredKernelStatistic,integral_const_mul]
    ring
  rw [hEq,abs_mul,abs_of_pos hW] at hω
  exact lt_of_mul_lt_mul_left (hBound.trans_lt hω) hW.le

end FixedMass
