import FixedMass.RareMarkedCellConcentration
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Weighted positive-integer moments of centered cells in the marked
Dyadic localization estimate. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable section
namespace FixedMass

private theorem rareMarkedCellRemainder_zero (x : ℝ) : rareMarkedCellRemainder 0 x = x := by
  have h : rareFormTruncate 0 x = 0 := by
    apply abs_eq_zero.1
    rw [abs_rareFormTruncate _ _ le_rfl,min_eq_right (abs_nonneg _)]
  rw [rareMarkedCellRemainder,mul_zero,h,sub_zero]

theorem eLpNorm_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {c : ℝ≥0} (hc : 0 < (c:ℝ)) (h : HasSubgaussianMGF X c μ) {p : ℕ} (hp : 0 < p) :
    eLpNorm X p μ ≤ ENNReal.ofReal ((1+2*Real.exp 1)*Real.sqrt (2*c)*Real.sqrt p) := by
  let σ := Real.sqrt (2*(c:ℝ))
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hNorm : eLpNorm (fun ω => |X ω|) p μ = eLpNorm X p μ := by
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm (p := (p:ℝ≥0∞)) (μ := μ) X)
  rw [← hNorm]
  apply eLpNorm_le_of_gaussian_envelope_tail μ hX.abs (fun _ => abs_nonneg _) hσ
    (show (1:ℝ) ≤ 2 by norm_num) _ hp
  intro u hu
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hCut : {ω | σ*u < |X ω|} ⊆ {ω | σ*u ≤ |X ω|} := by
    intro ω hω
    exact mem_setOf.2 (mem_setOf.1 hω).le
  have hReal := (measureReal_mono (μ := μ) hCut).trans (subGaussian_abs_tail h (mul_nonneg hσ.le hu₀))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal (by positivity)]
  have he : -(σ*u)^2/(2*(c:ℝ)) = -(u^2) := by
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*(c:ℝ))]
    field_simp [hc.ne'] <;> ring
  simpa only [he] using hReal

set_option maxHeartbeats 1300000 in
theorem eLpNorm_rare_marked_independent_weighted_cells {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : I → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (hInd : iIndepFun Z μ)
    {M S : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hMom : ∀ i (p : ℕ), 0 < p → eLpNorm (Z i) p μ ≤ ENNReal.ofReal (M*Real.sqrt p))
    (w : I → ℝ) (hw : (∑ i, (w i)^2) ≤ S^2) {p : ℕ} (hp : 0 < p) :
    let V := (rareMarkedCellVariance M : ℝ)
    let X (ω : Ω) := ∑ i,w i*(Z i ω-(∫ x,Z i x ∂μ))
    eLpNorm X p μ ≤ ENNReal.ofReal ((1+2*Real.exp 1)*Real.sqrt (2*V)*S*Real.sqrt p) := by
  intro V X
  let G (i : I) (ω : Ω) := Z i ω-∫ x,Z i x ∂μ
  let v : ℝ≥0 := rareMarkedCellVariance M
  let b (i : I) : ℝ≥0 := ((w i)^2).toNNReal*v
  let c : ℝ≥0 := (S^2).toNNReal*v
  have hv : 0 < (v:ℝ) := by
    have := Real.log_pos one_lt_two
    simp only [v,rareMarkedCellVariance,Real.coe_toNNReal']
    positivity
  have hc : 0 < (c:ℝ) := by
    rw [show (c:ℝ) = S^2*(v:ℝ) by simp only [c,NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _)]]
    exact mul_pos (sq_pos_of_pos hS) hv
  have hG (i : I) : HasSubgaussianMGF (G i) v μ := by
    have h := hasSubgaussianMGF_centered_rareMarkedCellRemainder (P := μ) (a := 0) (hZ i) le_rfl hM
      (fun p hp => by simpa only [zero_add] using hMom i p hp)
    simpa only [rareMarkedCellRemainder_zero] using h
  have hInd' : iIndepFun (fun i ω => w i*G i ω) μ :=
    hInd.comp (fun i z => w i*(z-∫ x,Z i x ∂μ)) (fun _ => measurable_const.mul (measurable_id.sub_const _))
  have hX : HasSubgaussianMGF X (∑ i,b i) μ := HasSubgaussianMGF.sum_of_iIndepFun hInd'
    (fun i _ => subGaussian_const_mul (hG i) (w i))
  have hm : (∑ i,(b i:ℝ)) ≤ c := by
    simp only [b,c,NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _),← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hw hv.le
  have hX' : HasSubgaussianMGF X c μ :=
    { integrable_exp_mul := hX.integrable_exp_mul
      mgf_le := fun t => (hX.mgf_le t).trans (Real.exp_le_exp.mpr (by
        push_cast
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (by norm_num))) }
  have hXm : Measurable X := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((hZ i).sub_const _)
  have hLp := eLpNorm_le_of_hasSubgaussianMGF hXm hc hX' hp
  have he : Real.sqrt (2*(c:ℝ)) = Real.sqrt (2*V)*S := by
    have hC : (c:ℝ) = S^2*V := by simp only [c,V,v,NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _)]
    rw [hC,show 2*(S^2*V) = (2*V)*S^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hS.le]
  simpa only [he,mul_assoc] using hLp

theorem eLpNorm_rare_marked_coloured_weighted_cells {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] {I : C → Type*} [∀ c, Fintype (I c)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ∀ c, I c → Ω → ℝ) (hZ : ∀ c i, Measurable (Z c i)) (hInd : ∀ c, iIndepFun (Z c) μ)
    {M S : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hMom : ∀ c i (p : ℕ), 0 < p → eLpNorm (Z c i) p μ ≤ ENNReal.ofReal (M*Real.sqrt p))
    (w : ∀ c, I c → ℝ) (hw : ∀ c, (∑ i, (w c i)^2) ≤ S^2) {p : ℕ} (hp : 0 < p) :
    let V := (rareMarkedCellVariance M : ℝ)
    let X (ω : Ω) := ∑ c, ∑ i,w c i*(Z c i ω-(∫ x,Z c i x ∂μ))
    eLpNorm X p μ ≤ ENNReal.ofReal ((Fintype.card C : ℝ)*((1+2*Real.exp 1)*Real.sqrt (2*V)*S*Real.sqrt p)) := by
  intro V X
  let F (c : C) (ω : Ω) := ∑ i,w c i*(Z c i ω-(∫ x,Z c i x ∂μ))
  let D := (1+2*Real.exp 1)*Real.sqrt (2*V)*S*Real.sqrt p
  have hF (c : C) : Measurable (F c) := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((hZ c i).sub_const _)
  have hp₁ : 1 ≤ (p:ℝ≥0∞) := by exact_mod_cast hp
  have hEq : X = ∑ c, F c := by funext ω; rw [Finset.sum_apply]
  rw [hEq]
  refine (eLpNorm_sum_le (fun c _ => (hF c).aestronglyMeasurable) hp₁).trans ?_
  calc
    _ ≤ ∑ _ : C, ENNReal.ofReal D := Finset.sum_le_sum fun c _ =>
      eLpNorm_rare_marked_independent_weighted_cells (Z c) (hZ c) (hInd c) hM hS (hMom c) (w c) (hw c) hp
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2000 in
theorem eLpNorm_rare_marked_weighted_cells_of_colour {Ω C I : Type*} [MeasurableSpace Ω]
    [Fintype C] [Fintype I] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (colour : I → C) (Z : I → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hInd : ∀ c, iIndepFun (fun i : {i // colour i = c} => Z i.1) μ)
    {M S : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hMom : ∀ i (p : ℕ), 0 < p → eLpNorm (Z i) p μ ≤ ENNReal.ofReal (M*Real.sqrt p))
    (w : I → ℝ) (hw : (∑ i, (w i)^2) ≤ S^2) {p : ℕ} (hp : 0 < p) :
    let V := (rareMarkedCellVariance M : ℝ)
    let X (ω : Ω) := ∑ i,w i*(Z i ω-(∫ x,Z i x ∂μ))
    eLpNorm X p μ ≤ ENNReal.ofReal ((Fintype.card C : ℝ)*((1+2*Real.exp 1)*Real.sqrt (2*V)*S*Real.sqrt p)) := by
  classical
  intro V X
  let Ic (c : C) := {i // colour i = c}
  have hVar (c : C) : (∑ i : Ic c, (w i.1)^2) ≤ S^2 := by
    have hEq : (∑ i : Ic c, (w i.1)^2) = ∑ i ∈ Finset.univ.image (Subtype.val : Ic c → I), (w i)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    rw [hEq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (w i))).trans hw
  let f : (Σ c, Ic c) ≃ I :=
    { toFun := fun i => i.2.1
      invFun := fun i => ⟨colour i,⟨i,rfl⟩⟩
      left_inv := by
        rintro ⟨c,i,hi⟩
        subst c
        rfl
      right_inv := fun _ => rfl }
  have hEq (ω : Ω) :
      (∑ c, ∑ i : Ic c, w i.1*(Z i.1 ω-(∫ z,Z i.1 z ∂μ))) = X ω := by
    have h := Equiv.sum_comp f (fun i => w i*(Z i ω-(∫ z,Z i z ∂μ)))
    rw [Fintype.sum_sigma] at h
    exact h
  have hX : (fun ω => ∑ c, ∑ i : Ic c, w i.1*(Z i.1 ω-(∫ z,Z i.1 z ∂μ))) = X := funext hEq
  have h := eLpNorm_rare_marked_coloured_weighted_cells (Ω := Ω) (C := C) (I := Ic) (μ := μ)
    (fun c (i : Ic c) => Z i.1) (fun _ i => hZ i.1) hInd
    hM hS (fun _ i => hMom i.1) (fun c (i : Ic c) => w i.1) hVar hp
  dsimp only at h
  exact hX ▸ h

theorem rareMarkedCellVariance_sqrt_scale {M : ℝ} (hM : 0 ≤ M) :
    Real.sqrt (2*(rareMarkedCellVariance M : ℝ)) = M*Real.sqrt (2*(rareMarkedCellVariance 1 : ℝ)) := by
  have hScale : (rareMarkedCellVariance M : ℝ) = M^2*(rareMarkedCellVariance 1 : ℝ) := by
    rw [rareMarkedCellVariance,rareMarkedCellVariance,Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    rw [div_pow,div_pow,one_pow]
    ring
  rw [hScale,show 2*(M^2*(rareMarkedCellVariance 1:ℝ)) = M^2*(2*(rareMarkedCellVariance 1:ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hM]

end FixedMass
