import FixedMass.RareRoughProfileExponential
import FixedMass.RareComplexKernelSchur

/-! The selected smoothed kernel propagates exponential localization
with its deterministic inverse-square operator bound. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem exists_rareRoughProfile_exterior_tail_of_weighted_input
    {γ β : ℝ} (hβ : 0 < β) (hγ : β < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {η C W : ℝ}, 0 < η → η ≤ 1 → 0 ≤ C → 0 ≤ W →
      ∀ (T : Coordinates 4 × Coordinates 4 → ℂ) (u : Coordinates 4 → ℝ) (v : EuclideanRealL2),
      Measurable T → Measurable u →
      (∀ x y, ‖T (x,y)‖ ≤ C*η⁻¹^6*Real.exp (-(γ*(dist x y/η)))) →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), v x = (∫ y,T (x,y)*(u y:ℂ)).re) →
      let f y := Real.exp (β*‖y‖)*u y
      Integrable (fun y : Coordinates 4 ↦ (f y)^2) → (∫ y : Coordinates 4,f y ^ 2) ≤ W^2 →
      ∀ R : ℝ, (∫ x in (closedBall (0:Coordinates 4) R)ᶜ, (v x)^2) ≤
        (B*C*W*Real.exp (-(β*R))/η^2)^2 := by
  obtain ⟨A,hA,hExp⟩ := exists_rareRoughProfile_exp_row_integral_le (sub_pos.mpr hγ)
  let B := A+1
  have hB : 0 < B := add_pos_of_nonneg_of_pos hA zero_lt_one
  refine ⟨B,hB.le,?_⟩
  intro η C W hη hη₁ hC hW T u v hT hu hKernel hApply f hf hFW R
  by_cases hCz : C=0
  · have hTz (x y : Coordinates 4) : T (x,y) = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [hCz,zero_mul] using hKernel x y) (norm_nonneg _)
    have hz : (fun x : Coordinates 4 ↦ (v x)^2) =ᵐ[volume] fun _ ↦ 0 := hApply.mono fun x hx ↦ by
      simp only [hx,hTz,zero_mul,integral_zero,Complex.zero_re,zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [integral_congr_ae (ae_restrict_of_ae hz),integral_zero]
    simp [hCz]
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCz)
  let K (z : Coordinates 4 × Coordinates 4) := ((Real.exp (β*(‖z.1‖-‖z.2‖)):ℝ):ℂ)*T z
  let k (z : Coordinates 4 × Coordinates 4) := C*η⁻¹^6*Real.exp (-((γ-β)*(dist z.1 z.2/η)))
  let H := B*C/η^2
  have hH : 0 < H := div_pos (mul_pos hB hCpos) (sq_pos_of_pos hη)
  have hk : Measurable k := by unfold k; fun_prop
  have hKm : Measurable K := by unfold K; fun_prop
  have hDom (z : Coordinates 4 × Coordinates 4) : ‖K z‖ ≤ k z := by
    have hX : ‖z.1‖-‖z.2‖ ≤ dist z.1 z.2 := by
      have hh := norm_sub_norm_le z.1 z.2
      simpa only [dist_eq_norm] using hh
    have hDist : dist z.1 z.2 ≤ dist z.1 z.2/η :=
      (le_div_iff₀ hη).mpr (mul_le_of_le_one_right dist_nonneg hη₁)
    have hExp' : β*(‖z.1‖-‖z.2‖) - γ*(dist z.1 z.2/η) ≤
        -((γ-β)*(dist z.1 z.2/η)) := by
      have hh := mul_le_mul_of_nonneg_left (hX.trans hDist) hβ.le
      linarith only [hh]
    rw [show K z = ((Real.exp (β*(‖z.1‖-‖z.2‖)):ℝ):ℂ)*T z from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (hKernel z.1 z.2) (Real.exp_pos _).le).trans
      ((by
        have he : Real.exp (β*(‖z.1‖-‖z.2‖))*Real.exp (-(γ*(dist z.1 z.2/η))) =
            Real.exp (β*(‖z.1‖-‖z.2‖)-γ*(dist z.1 z.2/η)) := by rw [← Real.exp_add]; rfl
        rw [← he]
        ring :
        Real.exp (β*(‖z.1‖-‖z.2‖))*(C*η⁻¹^6*Real.exp (-(γ*(dist z.1 z.2/η)))) =
          C*η⁻¹^6*Real.exp (β*(‖z.1‖-‖z.2‖)-γ*(dist z.1 z.2/η))).le.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp') (by positivity)))
  have hDb (z : Coordinates 4 × Coordinates 4) : k z ≤ C*η⁻¹^6 :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hγ.le) (div_nonneg dist_nonneg hη.le))))
  have hRow (x : Coordinates 4) : (∫ y,k (x,y)) ≤ H := by
    change (∫ y,C*η⁻¹^6*Real.exp (-((γ-β)*(dist x y/η)))) ≤ _
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hExp hη x).2 (by positivity)).trans ?_
    have he : C*η⁻¹^6*(A*η^4) = A*C/η^2 := by field_simp [hη.ne']; ring
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC) (sq_nonneg _)
  have hCol (y : Coordinates 4) : (∫ x,k (x,y)) ≤ H := by simpa only [k,dist_comm] using hRow y
  have hKI₁ (x : Coordinates 4) : Integrable (fun y ↦ k (x,y)) := ((hExp hη x).1.const_mul _)
  have hKI₂ (y : Coordinates 4) : Integrable (fun x ↦ k (x,y)) := by simpa only [k,dist_comm] using hKI₁ y
  have hfM : Measurable f := by unfold f; fun_prop
  obtain ⟨hKI,hGI,hG⟩ := integral_sq_apply_complex_kernel_le_of_schur hKm hk hDom hDb hH
    hKI₁ (.of_forall hKI₂) hRow (.of_forall hCol) hfM hf
  let G (x : Coordinates 4) := ∫ y,K (x,y)*(f y:ℂ)
  have he (x : Coordinates 4) : G x = ((Real.exp (β*‖x‖):ℝ):ℂ)*(∫ y,T (x,y)*(u y:ℂ)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      dsimp only [K,f]
      rw [Complex.ofReal_mul,← mul_assoc, mul_assoc (↑(Real.exp (β*(‖x‖-‖y‖)))) (T (x,y)),
        mul_comm (T (x,y)) (↑(Real.exp (β*‖y‖))),← mul_assoc,
        ← Complex.ofReal_mul,← Real.exp_add,
        show β*(‖x‖-‖y‖)+β*‖y‖ = β*‖x‖ by ring,mul_assoc]
  have hPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)).restrict ((closedBall (0:Coordinates 4) R)ᶜ),
      (v x)^2 ≤ Real.exp (-(2*β*R))*‖G x‖^2 := by
    apply (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mpr
    filter_upwards [hApply] with x hx hR
    have hR' : R ≤ ‖x‖ := le_of_lt (by simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hR)
    have hh : Real.exp (β*‖x‖)*‖v x‖ ≤ ‖G x‖ := by
      rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hx,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le
    have hExp' : Real.exp (β*R) ≤ Real.exp (β*‖x‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR' hβ.le)
    have hSq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      ((mul_le_mul_of_nonneg_right hExp' (norm_nonneg _)).trans hh) 2
    rw [mul_pow,Real.norm_eq_abs,sq_abs,← Real.exp_nat_mul] at hSq
    have hS : (v x)^2 ≤ (Real.exp (2*β*R))⁻¹*‖G x‖^2 := by
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      simpa only [Nat.cast_ofNat,mul_assoc,mul_comm (Real.exp _)] using hSq
    rwa [← Real.exp_neg] at hS
  have hMono := integral_mono_ae (rareEuclideanL2_integrable_sq v).restrict
    (hGI.const_mul (Real.exp (-(2*β*R)))).restrict hPoint
  rw [integral_const_mul] at hMono
  refine hMono.trans ((mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
    (.of_forall fun _ ↦ sq_nonneg _) hGI) (Real.exp_pos _).le).trans ?_)
  refine (mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left hFW (sq_nonneg _)))
    (Real.exp_pos _).le).trans_eq ?_
  have hExp₂ : Real.exp (-(2*β*R)) = (Real.exp (-(β*R)))^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hExp₂]
  dsimp only [H]
  ring

end FixedMass
