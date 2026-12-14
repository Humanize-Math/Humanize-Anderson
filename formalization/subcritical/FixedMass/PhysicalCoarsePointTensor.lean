import FixedMass.PhysicalHeatFirstDifference
import FixedMass.PhysicalCoarseGaussianTestBound

/-! The weighted pointwise heat tensor restricted to a neighborhood of
the diagonal. Restriction leaves its diagonal variance unchanged. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

def coarsePointDiagonalCutoff {L : ℝ} [Fact (0 < L)] (u v : PAMTorus L) : ℝ :=
  max 0 (min 1 (2-dist u v))

theorem coarsePointDiagonalCutoff_nonneg {L : ℝ} [Fact (0 < L)] (u v : PAMTorus L) :
    0 ≤ coarsePointDiagonalCutoff u v := le_max_left _ _

theorem coarsePointDiagonalCutoff_le_one {L : ℝ} [Fact (0 < L)] (u v : PAMTorus L) :
    coarsePointDiagonalCutoff u v ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem coarsePointDiagonalCutoff_self {L : ℝ} [Fact (0 < L)] (u : PAMTorus L) :
    coarsePointDiagonalCutoff u u = 1 := by
  norm_num [coarsePointDiagonalCutoff]

theorem coarsePointDiagonalCutoff_eq_zero {L : ℝ} [Fact (0 < L)] {u v : PAMTorus L} (h : 2 ≤ dist u v) :
    coarsePointDiagonalCutoff u v = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

theorem continuous_coarsePointDiagonalCutoff {L : ℝ} [Fact (0 < L)] :
    Continuous (uncurry (coarsePointDiagonalCutoff (L := L))) := by
  change Continuous (fun z : PAMTorus L × PAMTorus L ↦ max 0 (min 1 (2-dist z.1 z.2)))
  exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_dist))

def coarseClippedPointHeatTensor {L : ℝ} [Fact (0 < L)] {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (y : PAMTorus L) : C(PAMTorus L × PAMTorus L,ℝ) :=
  ⟨fun z ↦ (1+‖y‖)^16*compactTorusHeat4 L s (-z.1)*compactTorusHeat4 L t (y-z.2)*
    coarsePointDiagonalCutoff z.1 z.2,
    ((continuous_const.mul ((uvCompactTorusHeat4_continuous hs).comp continuous_fst.neg)).mul
      ((uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_snd))).mul
      continuous_coarsePointDiagonalCutoff⟩

theorem one_add_norm_le_three_factor_of_nearDiagonal {L : ℝ} [Fact (0 < L)]
    (u v y : PAMTorus L) {D : ℝ} (hD : 0 ≤ D) (hNear : dist u v ≤ D) :
    1+‖y‖ ≤ (1+D)*(1+‖u‖)*(1+‖y-v‖) := by
  have hDist : ‖y‖ ≤ ‖u‖+D+‖y-v‖ := by
    have h₁ := norm_add_le (y-v) v
    rw [sub_add_cancel] at h₁
    have h₂ := norm_add_le (v-u) u
    rw [sub_add_cancel,← dist_eq_norm,dist_comm v u] at h₂
    linarith only [h₁,h₂,hNear]
  nlinarith only [hDist,hD,norm_nonneg u,norm_nonneg (y-v),
    mul_nonneg hD (norm_nonneg u),mul_nonneg hD (norm_nonneg (y-v)),
    mul_nonneg (norm_nonneg u) (norm_nonneg (y-v)),
    mul_nonneg (mul_nonneg hD (norm_nonneg u)) (norm_nonneg (y-v))]

set_option maxHeartbeats 850000 in
theorem exists_coarseClippedPointHeatTensor_weighted_bound {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L s t : ℝ} [Fact (0 < L)] (hL : 2*Real.sqrt T ≤ L)
      (hs : s ∈ Icc τ T) (ht : t ∈ Icc τ T) (y u v : PAMTorus L),
      ‖coarseClippedPointHeatTensor (hτ.trans_le hs.1) (hτ.trans_le ht.1) y (u,v)‖ ≤
        B*((1+‖u‖^2)^6)⁻¹ := by
  obtain ⟨A,hA,hHeat⟩ := exists_weighted_coarsePeriodic_heat_le hτ hT 28
  let B := 3^16*A^2
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro L s t _ hL hs ht y u v
  let S := compactTorusHeat4 L s (-u)
  let T' := compactTorusHeat4 L t (y-v)
  let U := 1+‖u‖
  let V := 1+‖y-v‖
  have hS : 0 ≤ S := periodHeat4Real_nonneg _ _ _
  have hT' : 0 ≤ T' := periodHeat4Real_nonneg _ _ _
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hχ := coarsePointDiagonalCutoff_nonneg u v
  change ‖(1+‖y‖)^16*S*T'*coarsePointDiagonalCutoff u v‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hv : 2 ≤ dist u v
  · rw [coarsePointDiagonalCutoff_eq_zero hv,mul_zero]
    positivity
  have hSep := one_add_norm_le_three_factor_of_nearDiagonal u v y (by norm_num : (0:ℝ) ≤ 2) (le_of_not_ge hv)
  have hSep' : (1+‖y‖)^16 ≤ 3^16*U^16*V^16 := by
    rw [← mul_pow,← mul_pow]
    have h : (1+‖y‖)^16 ≤ ((1+2)*(1+‖u‖)*(1+‖y-v‖))^16 := pow_le_pow_left₀ (by positivity) hSep 16
    simpa only [U,V,show (1:ℝ)+2=3 by norm_num] using h
  have hSU : U^28*S ≤ A := by simpa only [U,S,norm_neg] using hHeat hL hs (-u)
  have hTV : V^28*T' ≤ A := hHeat hL ht (y-v)
  have hP : (1+‖u‖^2)^6 ≤ U^12 := by
    rw [show (12:ℕ) = 2*6 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by dsimp only [U]; nlinarith only [norm_nonneg u]) _
  have hV₁ : 1 ≤ V^12 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (1+‖u‖^2)^6)]
  calc
    _ ≤ (3^16*U^16*V^16*S*T')*U^12 :=
      mul_le_mul
        ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSep' hS) hT')
          (coarsePointDiagonalCutoff_le_one u v) hχ (by positivity)).trans_eq (mul_one _)) hP
        (by positivity) (by positivity)
    _ ≤ ((3^16*U^16*V^16*S*T')*U^12)*V^12 :=
      le_mul_of_one_le_right (by positivity) hV₁
    _ = 3^16*((U^28*S)*(V^28*T')) := by
      rw [show (28:ℕ) = 16+12 by decide,pow_add U 16 12,pow_add V 16 12]
      ac_rfl
    _ ≤ B := by
      have h : (U^28*S)*(V^28*T') ≤ A*A := mul_le_mul hSU hTV (by positivity) hA
      simpa only [B,pow_two A] using mul_le_mul_of_nonneg_left h (show 0 ≤ (3:ℝ)^16 by positivity)

set_option maxHeartbeats 850000 in
theorem exists_coarseClippedPointHeatTensor_diagonal_sq_le {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L s t : ℝ} [Fact (0 < L)] (hL : 2*Real.sqrt T ≤ L)
      (hs : s ∈ Icc τ T) (ht : t ∈ Icc τ T) (y : PAMTorus L),
      (∫ u, (coarseClippedPointHeatTensor (hτ.trans_le hs.1) (hτ.trans_le ht.1) y (u,u))^2) ≤ B := by
  obtain ⟨B,hB,h⟩ := exists_coarsePeriodic_weightedHeatPair_diagonal_sq_le hτ hT
  refine ⟨B,hB,?_⟩
  intro L s t _ hL hs ht y
  have h' := h hL hs ht 0 y
  simp only [dist_zero_left] at h'
  have hEq (u : PAMTorus L) :
      (coarseClippedPointHeatTensor (hτ.trans_le hs.1) (hτ.trans_le ht.1) y (u,u))^2 =
        (1+‖y‖)^32*(compactTorusHeat4 L s u*compactTorusHeat4 L t (u-y))^2 := by
    change ((1+‖y‖)^16*compactTorusHeat4 L s (-u)*compactTorusHeat4 L t (y-u)*
      coarsePointDiagonalCutoff u u)^2 = _
    rw [coarsePointDiagonalCutoff_self,mul_one,show y-u = -(u-y) by abel,
      compactTorusHeat4_even,compactTorusHeat4_even,show (32:ℕ) = 16*2 by decide,pow_mul]
    ring
  simp_rw [hEq]
  rw [integral_const_mul]
  simpa only [sub_zero] using h'

end FixedMass
