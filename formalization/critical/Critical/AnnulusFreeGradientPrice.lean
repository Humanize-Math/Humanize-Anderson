import Critical.AnnulusFreeExceptional

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Real
open scoped ENNReal
set_option maxHeartbeats 510000

variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : Ω → (U →L[ℝ] ℝ)} {S : Set Ω} {N A P c g D C : ℝ}

theorem projected_exception (ha : 1 ≤ A)
    (hp : 0 ≤ P) (hc : 0 < c) (hu : c ≤ exp A)
    (hg : 0 < g) (ht : g ≤ 1) (hS : MeasurableSet S) (hd : μ.real S ≤ D)
    (hf : Integrable F μ) (hr : ∀ z, ‖F z‖ ≤ exp ((P+24)*A))
    (Q : U →L[ℝ] U) (hq : ‖Q‖ ≤ 1)
    (hC : 0 ≤ C) (h : ∀ᵐ z ∂μ, z ∉ S → ∀ u, |F z (Q u)| ≤ (C/2)*‖u‖) :
    let M := exp ((P+18)*A)
    Even.Bound μ 2 (fun z => (F z).comp Q)
      ((C + sqrt (D*M/(c/8*g/2))*M)/2) := by
  intro M
  let L : (U →L[ℝ] ℝ) →L[ℝ] (U →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ U U ℝ).flip Q
  have hm : AEStronglyMeasurable (L ∘ F) μ := L.continuous.comp_aestronglyMeasurable hf.1
  have hD : 0 ≤ D := measureReal_nonneg.trans hd
  have he := budget_exception ha hp hc hu hg ht hD
  have hM : 0 < M := exp_pos _
  refine second_of_exception hS hd hC (by positivity) hm ?_ ?_ he
  · filter_upwards [h] with z hz
    intro hs
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    exact hz hs
  intro z
  exact ((F z).opNorm_comp_le Q).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hq).trans (hr z))

theorem hidden_cost (hA : 1 ≤ A) (hn' : N ≤ A) (hc : c ≤ N) (hu : g ≤ exp A) (hg : 0 ≤ g) :
    exp ((P+18)*A) + c*g^6*exp ((P+16)*A) ≤ exp ((P+24)*A) := by
  have he := add_one_le_exp A
  have hl : exp ((P+18)*A) ≤ exp ((P+23)*A) :=
    exp_le_exp.mpr (by nlinarith only [hA])
  have hu' : c*g^6*exp ((P+16)*A) ≤ exp ((P+23)*A) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (show c ≤ exp A by linarith only [he,hc,hn'])
        (pow_le_pow_left₀ hg hu 6) (by positivity) (exp_pos A).le)
      (exp_pos ((P+16)*A)).le).trans_eq ?_
    rw [←exp_nat_mul,←exp_add,←exp_add]
    push_cast
    congr 1
    ring
  refine (add_le_add hl hu').trans ?_
  rw [← two_mul,show (P+24)*A = A+(P+23)*A by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hA,he]) (exp_pos _).le

end Critical.Tangent.FreeSum
