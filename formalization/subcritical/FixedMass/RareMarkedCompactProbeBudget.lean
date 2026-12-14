import FixedMass.RareMarkedPhysicalTensor
import FixedMass.RareMarkedPhysicalGramLimit
import FixedMass.RareCenteredTestedLaplacian

/-! The dense compact smooth probes for the marked Gram admit the same
uniform physical tensor bound at every earlier time in their clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

private theorem rareCompactProbe_weight_bound (f : RareWeakPDETest) :
    ∃ C > 0, ∀ x, (1+‖x‖)^12*‖f.value x‖ ≤ C := by
  have hC : Continuous (fun x : Coordinates 4 => (1+‖x‖)^12*‖f.value x‖) :=
    ((continuous_const.add continuous_norm).pow 12).mul f.smooth.continuous.norm
  obtain ⟨A,hA⟩ := f.compact.exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun x => ?_⟩
  by_cases hx : x ∈ tsupport f.value
  · exact (le_abs_self _).trans ((hA x hx).trans (le_max_right _ _))
  · have h0 : f.value x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    rw [h0,norm_zero,mul_zero]
    exact zero_le_one.trans (le_max_left _ _)

set_option maxHeartbeats 2300000 in
theorem exists_eventually_markedCompactProbe_budget
    (d : RareRayleighScales) {α : ℝ} (hα : 0 < α) (f k : RareWeakPDETest)
    (hScale : ∀ j n, d.τ j n ≤ ((d.L n)⁻¹)^2) :
    ∃ C > 0, ∀ᶠ n in atTop,
    ∃ F K : Unit → C(UnitTorus, ℝ),
      ∀ j,
      let t := α*d.τ j n
      let ht := mul_nonneg hα.le (d.hτ₀ j n).le
      let Q := physicalMixedHeatTensorFunctional (fun _ : Unit => (d.L n)^2) F K
        (fun _ => t) (fun _ => t) (fun _ => ht) (fun _ => ht)
      (∀ J, (d.physicalMarkedProbePair hα j n J f.asLp k.asLp).re = Q J) ∧
      ∀ v ∈ Icc 0 t, ∀ x y, ‖physicalResidualTensorTest (fun _ : Unit => (d.L n)^2) F K
        (fun _ => t) (fun _ => t) v (x,y)‖ ≤
        C/((d.L n)⁻¹)^4*coarsePolynomialWeight (d.L n)⁻¹ x := by
  obtain ⟨A,hA,hfA⟩ := rareCompactProbe_weight_bound f
  obtain ⟨E,hE,hkE⟩ := rareCompactProbe_weight_bound k
  obtain ⟨B,hB,hRes⟩ := exists_rarePhysicalMarkedResidual_bound hα.le
  refine ⟨B*A*E,by positivity,?_⟩
  filter_upwards [eventually_support_subset_rareCenteredOpenCell d.hL f,
    eventually_support_subset_rareCenteredOpenCell d.hL k] with n hfS hkS
  letI : Fact (0 < d.L n) := d.hL₀ n
  let F (_ : Unit) := rarePhysicalOuterTest (d.L n) f.smooth.continuous f.compact hfS
  let K (_ : Unit) := rarePhysicalOuterTest (d.L n) k.smooth.continuous k.compact hkS
  refine ⟨F,K,fun j => ⟨?_,?_⟩⟩
  · intro J
    exact d.marked_probe_pair_eq_physical_tensor n (mul_nonneg hα.le (d.hτ₀ j n).le) J
      f.smooth.continuous k.smooth.continuous f.compact k.compact hfS hkS f.asLp k.asLp
      (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)
  · intro v hv x y
    have hΔ : α*d.τ j n-v ∈ Icc 0 (α*((d.L n)⁻¹)^2) :=
      ⟨sub_nonneg.mpr hv.2,(sub_le_self _ hv.1).trans (mul_le_mul_of_nonneg_left (hScale j n) hα.le)⟩
    exact hRes (d.L n) f.smooth.continuous k.smooth.continuous f.compact k.compact hfS hkS hA.le hE.le hfA hkE hΔ hΔ x y

end RareRayleighScales
end FixedMass
