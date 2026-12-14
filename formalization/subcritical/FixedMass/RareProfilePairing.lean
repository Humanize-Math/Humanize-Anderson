import FixedMass.RareCutoffHeatProbe
import FixedMass.RareLocalPairing
import Mathlib.Analysis.SpecificLimits.Normed

/-! Passage to the limit in the (V_eta P_eta) term, with the selected
weighted error and tail estimates left as explicit mathematical inputs. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem tendsto_rare_geometric_polynomial (η : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    {Q q β : ℝ} (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hScale : ∀ j, η j ≤ Q*q^j) (hβ : 0 < β) (p : ℕ) :
    Tendsto (fun j : ℕ => (((j : ℝ)+1)^p) * η j ^ β) atTop (𝓝 0) := by
  have hqb : 0 < q ^ β := Real.rpow_pos_of_pos hq β
  have hqb₁ : q ^ β < 1 := Real.rpow_lt_one hq.le hq₁ hβ
  have h := tendsto_pow_const_mul_const_pow_of_lt_one p hqb.le hqb₁
  have hM : Tendsto (fun j : ℕ => (2 : ℝ)^p * Q^β * ((j : ℝ)^p * (q^β)^j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul ((2 : ℝ)^p * Q^β)
  refine squeeze_zero' (.of_forall fun j => by have hj := hη j; positivity) ?_ hM
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hPow₁ : ((j : ℝ)+1)^p ≤ (2*(j : ℝ))^p :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hj']) p
  have hPow₂ : η j ^ β ≤ (Q*q^j)^β := Real.rpow_le_rpow (hη j).le (hScale j) hβ.le
  rw [Real.mul_rpow hQ (pow_nonneg hq.le _),← Real.rpow_pow_comm hq.le β] at hPow₂
  refine (mul_le_mul hPow₁ hPow₂ (Real.rpow_nonneg (hη j).le _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

private theorem rareRealL2Multiply_inner_symmetric (χ : Coordinates 4 → ℝ) (hχ : Measurable χ)
    {B : ℝ} (hB : 0 ≤ B) (hχBound : ∀ x, ‖χ x‖ ≤ B) (a b : EuclideanRealL2) :
    let M := boundedRealL2Multiply χ hχ hB hχBound
    ⟪a,M b⟫_ℝ = ⟪M a,b⟫_ℝ := by
  intro M
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedRealL2Multiply_coe hχ hB hχBound a,
    boundedRealL2Multiply_coe hχ hB hχBound b] with x h₁ h₂
  change ⟪a x,M b x⟫_ℝ = ⟪M a x,b x⟫_ℝ
  rw [h₁,h₂,RCLike.inner_apply',RCLike.inner_apply',RCLike.conj_to_real,RCLike.conj_to_real]
  ring

def rareContinuousCompactLp (g : Coordinates 4 → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    EuclideanRealL2 :=
  (hg.memLp_of_hasCompactSupport hc).toLp g

theorem rareContinuousCompactLp_coe (g : Coordinates 4 → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ⇑(rareContinuousCompactLp g hg hc) =ᵐ[(volume : Measure (Coordinates 4))] g :=
  MemLp.coeFn_toLp _

def RareProfileWeightedError (k : RareWeakPDETest) (h : EuclideanRealL2)
    (w : ℕ → EuclideanRealL2) (η : ℕ → ℝ) (α A : ℝ) (p : ℕ) : Prop :=
  ∀ j (g : Coordinates 4 → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) (N : ℝ),
    0 ≤ N → (∀ x, rareProfileWeight x * ‖g x‖ ≤ N) →
    ‖⟪w j,rareContinuousCompactLp g hg hc⟫_ℝ -
      (∫ x, h x * rareScaledHeatFn (α*(η j)^2) k.value x *
        rareEuclideanHeatAtTime (α*(η j)^2) (rareContinuousCompactLp g hg hc) x)‖ ≤
      A * ((j : ℝ)+1)^p * (η j)^2 * N

/-- Quantitative analytic passage of the local test in the first
potential term. The assumptions are the selected weighted comparison, the
polynomial and tail bounds on the selected kernels, and the heat rate of
the weak solution. -/
theorem tendsto_rareProfilePairing
    (k : RareWeakPDETest) (h u : EuclideanRealL2) (w : ℕ → EuclideanRealL2)
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) {Q q : ℝ}
    (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1) (hScale : ∀ j, η j ≤ Q*q^j)
    {α β U A W B : ℝ} (hα₀ : 0 ≤ α) (hα : α < 1) (hβ : 0 < β)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hW : 0 ≤ W) (hB : 0 ≤ B) (p : ℕ)
    (χ : Coordinates 4 → ℝ) (hχ : Continuous χ) (hχComp : HasCompactSupport χ)
    (hχBound : ∀ x, ‖χ x‖ ≤ B) (hPlateau : ∀ x, k.value x * χ x = k.value x)
    (hHeatRate : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t u-u‖ ≤ U*t^β)
    (hPoly : ∀ j, ‖w j‖ ≤ W*((j : ℝ)+1)^p)
    (hTail : let M := boundedRealL2Multiply χ hχ.measurable hB hχBound
      Tendsto (fun j => ‖w j-M (w j)‖) atTop (𝓝 0))
    (hWeighted : RareProfileWeightedError k h w η α A p) :
    Tendsto (fun j => ⟪w j,rareEuclideanHeatAtTime ((1-α)*(η j)^2) u⟫_ℝ) atTop
      (𝓝 (∫ x, h x * k.value x * u x)) := by
  let M : EuclideanRealL2 →L[ℝ] EuclideanRealL2 := boundedRealL2Multiply χ hχ.measurable hB hχBound
  let c (j : ℕ) := (1-α)*(η j)^2
  let t (j : ℕ) := α*(η j)^2
  let z (j : ℕ) := rareEuclideanHeatAtTime (η j) u
  let y (j : ℕ) := rareEuclideanHeatAtTime (c j) u
  let v (j : ℕ) := M (z j)
  have hηLim : Tendsto η atTop (𝓝 0) := by
    have h := tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hScale zero_lt_one 0
    simpa only [pow_zero,Real.rpow_one,one_mul] using h
  have htLim : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (hηLim.pow 2).const_mul α
  have hProduct := tendsto_rareSmoothed_localDistributionPairing k h u χ hχ.measurable hB hχBound
    hPlateau η t hηLim htLim
  have hC (j : ℕ) : 0 < c j := mul_pos (sub_pos.mpr hα) (sq_pos_of_pos (hη j))
  have hCL (j : ℕ) : c j ≤ η j := by
    exact (mul_le_of_le_one_left (sq_nonneg _) (show 1-α ≤ 1 by linarith only [hα₀])).trans
      ((pow_two (η j)).symm ▸ (mul_le_of_le_one_left (hη j).le (hη₁ j)))
  have hReplace (j : ℕ) : ‖y j-z j‖ ≤ (2*U)*(η j)^β := by
    have h₁ := hHeatRate (c j) (hC j) ((hCL j).trans (hη₁ j))
    have h₂ := hHeatRate (η j) (hη j) (hη₁ j)
    have h₃ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hC j).le (hCL j) hβ.le) hU
    have h₄ : ‖y j-z j‖ ≤ ‖y j-u‖ + ‖z j-u‖ := by
      rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm (z j)]
      exact dist_triangle _ _ _
    change ‖y j-u‖ ≤ U*(c j)^β at h₁
    change ‖z j-u‖ ≤ U*(η j)^β at h₂
    have hAlg : (2*U)*(η j)^β = U*(η j)^β + U*(η j)^β := by ring
    linarith only [h₁,h₂,h₃,h₄,hAlg]
  have hZ (j : ℕ) : ‖z j‖ ≤ ‖u‖ := ((rareEuclideanHeatAtTime (η j)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le (η j)) (norm_nonneg _)).trans_eq (one_mul _))
  obtain ⟨D,hD,hχW⟩ := exists_rareProfileWeight_bounds hχ hχComp
  let g (j : ℕ) := rareCutoffHeatProbe χ (η j) u
  have hg (j : ℕ) : Continuous (g j) := rareCutoffHeatProbe_continuous hχ (hη j) u
  have hComp (j : ℕ) : HasCompactSupport (g j) := rareCutoffHeatProbe_compact hχComp (η j) u
  have hV (j : ℕ) : rareContinuousCompactLp (g j) (hg j) (hComp j) = v j := by
    apply Lp.ext
    have hZ' : ⇑(z j) =ᵐ[(volume : Measure (Coordinates 4))] rareEuclideanHeatFn (η j) u := by
      change ⇑(rareEuclideanHeatAtTime (η j) u) =ᵐ[(volume : Measure (Coordinates 4))] _
      rw [rareEuclideanHeatAtTime,dif_pos (hη j)]
      exact rareEuclideanHeat_coe (hη j) u
    filter_upwards [rareContinuousCompactLp_coe (g j) (hg j) (hComp j),hZ',
      boundedRealL2Multiply_coe hχ.measurable hB hχBound (z j)] with x h₁ h₂ h₃
    rw [h₁,h₃,h₂]
    rfl
  let R (j : ℕ) := ∫ x, h x * rareScaledHeatFn (t j) k.value x * rareEuclideanHeatAtTime (t j) (v j) x
  have hWeightedDist (j : ℕ) : dist (R j) ⟪w j,v j⟫_ℝ ≤
      (A*D*(4*Real.pi)⁻¹*‖u‖) * (((j : ℝ)+1)^p * η j) := by
    let N := D * (4*Real.pi*η j)⁻¹ * ‖u‖
    have hN : 0 ≤ N := by dsimp only [N]; have hj := hη j; positivity
    have h := hWeighted j (g j) (hg j) (hComp j) N hN fun x =>
      rareCutoffHeatProbe_weight_bound χ hχW (hη j) u x
    rw [hV j] at h
    rw [dist_comm,dist_eq_norm]
    refine h.trans_eq ?_
    dsimp only [N]
    rw [mul_inv]
    have he : (η j)^2*(η j)⁻¹ = η j := by field_simp [(hη j).ne']; ring
    calc
      _ = (A*D*(4*Real.pi)⁻¹*‖u‖) * (((j : ℝ)+1)^p * ((η j)^2*(η j)⁻¹)) := by ring
      _ = _ := by rw [he]
  have hSmall : Tendsto (fun j : ℕ => ((j : ℝ)+1)^p * η j) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hScale zero_lt_one p
  have hP₁ : Tendsto (fun j => ⟪w j,v j⟫_ℝ) atTop (𝓝 (∫ x, h x * k.value x * u x)) := by
    refine hProduct.congr_dist ?_
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall hWeightedDist) ?_
    simpa only [mul_zero] using hSmall.const_mul (A*D*(4*Real.pi)⁻¹*‖u‖)
  have hP₂ : Tendsto (fun j => ⟪w j,z j⟫_ℝ) atTop (𝓝 (∫ x, h x * k.value x * u x)) := by
    refine hP₁.congr_dist ?_
    refine squeeze_zero' (g := fun j => ‖w j-M (w j)‖*‖u‖)
      (.of_forall fun _ => dist_nonneg) (.of_forall fun j => ?_) ?_
    · rw [dist_comm,dist_eq_norm]
      change ‖⟪w j,z j⟫_ℝ - ⟪w j,M (z j)⟫_ℝ‖ ≤ ‖w j-M (w j)‖*‖u‖
      rw [rareRealL2Multiply_inner_symmetric χ hχ.measurable hB hχBound,← inner_sub_left]
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul_of_nonneg_left (hZ j) (norm_nonneg _))
    · simpa only [zero_mul] using hTail.mul_const ‖u‖
  have hSmall' := tendsto_rare_geometric_polynomial η hη hQ hq hq₁ hScale hβ p
  refine hP₂.congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun j => ?_)
    (show Tendsto (fun j : ℕ => W*(2*U)*(((j : ℝ)+1)^p * (η j)^β)) atTop (𝓝 0) by
      simpa only [mul_zero] using hSmall'.const_mul (W*(2*U)))
  rw [dist_comm,dist_eq_norm,← inner_sub_right]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ((mul_le_mul (hPoly j) (hReplace j) (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

end FixedMass
