import FixedMass.RareCenteredPhysicalProbeApprox
import FixedMass.RareStrongApproximation

/-! The regularized heat probes converge strongly at each fixed positive
relative radius on the same sequence as the weak resolvents. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem tendsto_moving_apply_of_eventually_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (u : ℕ → E) (f y : E) {B : ℝ} (hB : 0 ≤ B)
    (hNorm : ∀ᶠ n in atTop, ‖A n‖ ≤ B)
    (hu : Tendsto u atTop (𝓝 f)) (hAf : Tendsto (fun n => A n f) atTop (𝓝 y)) :
    Tendsto (fun n => A n (u n)) atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hB' : 0 < 2*(B+1) := by positivity
  filter_upwards [hNorm,(Metric.tendsto_nhds.1 hu) (ε/(2*(B+1))) (div_pos hε hB'),
    (Metric.tendsto_nhds.1 hAf) (ε/2) (half_pos hε)] with n hn h₁ h₂
  have hDist : dist (A n (u n)) (A n f) ≤ B*dist (u n) f := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hδ : B*dist (u n) f ≤ ε/2 := by
    have h₃ := mul_le_mul_of_nonneg_left h₁.le hB
    apply h₃.trans
    have h₄ := mul_le_mul_of_nonneg_right (show B ≤ B+1 by linarith) (div_nonneg hε.le hB'.le)
    exact h₄.trans_eq (by field_simp [show B+1 ≠ 0 by positivity]; ring)
  exact (dist_triangle _ (A n f) _).trans_lt (by linarith only [hDist,hδ,h₂])

set_option maxHeartbeats 2600000 in
theorem exists_tendsto_rareCenteredUnitCutoffProbe (L τ s : ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hτ₀ : ∀ n, 0 < τ n) (hs₀ : ∀ n, 0 < s n) {m t a : ℝ}
    (hm : 0 < m) (ht : 0 < t) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hτ : Tendsto (fun n => (L n)^2*τ n) atTop (𝓝 t)) (hs : Tendsto s atTop (𝓝 a))
    (x : Coordinates 4) :
    ∃ f : EuclideanRealL2, Tendsto (fun n => @rareCenteredUnitCutoffProbe (L n) (hL₀ n) m (τ n) (s n)
      hm (hτ₀ n) (hs₀ n) x) atTop (𝓝 f) := by
  let r (n : ℕ) := (L n)⁻¹
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (hL₀ n).out
  let q (n : ℕ) := (L n)^2*τ n
  let c (n : ℕ) := m/(L n)^2
  have hq (n : ℕ) : 0 < q n := mul_pos (sq_pos_of_pos (hL₀ n).out) (hτ₀ n)
  have hc (n : ℕ) : 0 < c n := div_pos hm (sq_pos_of_pos (hL₀ n).out)
  let A (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusCorrection (L n) (c n) (q n) (hL₀ n) (hc n) (hq n))
  let H (n : ℕ) := @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n) (hs₀ n) x
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hc₀ : Tendsto c atTop (𝓝 0) := by
    have h := (hr₀.pow 2).const_mul m
    simpa only [c,r,inv_pow,← div_eq_mul_inv,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using h
  obtain ⟨f,_,hF⟩ := exists_tendsto_rareCenteredUnitHeatVector L s hL₀ hs₀ ha hL hs x
  have hA₁ : ∀ᶠ n in atTop, ‖A n‖ ≤ (t/2)⁻¹ := by
    filter_upwards [hτ.eventually (Ioi_mem_nhds (show t/2 < t by linarith only [ht]))] with n hn
    letI : Fact (0 < L n) := hL₀ n
    refine (rareCenteredRealize_norm_le _).trans ((torusFourierMultiplier_norm_le _ _ _).trans ?_)
    exact inv_anti₀ (half_pos ht) hn.le
  have hAH : Tendsto (fun n => A n (H n)) atTop (𝓝 (rareEuclideanCorrection ht f)) :=
    tendsto_moving_apply_of_eventually_norm_le A H f _ (inv_nonneg.mpr (half_pos ht).le) hA₁ hF
      (tendsto_rareCenteredCorrection L c q hL₀ hc hq ht hL hc₀ hτ f)
  have hMass : Tendsto (fun n => (m*(r n)^2) • H n) atTop (𝓝 (0 : EuclideanRealL2)) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_smul] using
      (((hr₀.pow 2).const_mul m).smul hF)
  obtain ⟨B,hB,hHeat⟩ := exists_physicalHeatVector_norm_le_inverse
  let D := 256*B/a^3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  apply exists_tendsto_of_eventual_approximants
  intro ε hε
  let d := ε/(D+1)
  have hd : 0 < d := div_pos hε (by positivity)
  let H' (n : ℕ) := @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n+d) (add_pos (hs₀ n) hd) x
  obtain ⟨f',_,hF'⟩ := exists_tendsto_rareCenteredUnitHeatVector L (fun n => s n+d) hL₀
    (fun n => add_pos (hs₀ n) hd) (add_pos ha hd) hL (hs.add_const d) x
  let Ap (n : ℕ) := (m*(r n)^2) • H n+d⁻¹ • (H n-H' n)+A n (H n)
  refine ⟨Ap,0+d⁻¹ • (f-f')+rareEuclideanCorrection ht f,
    (hMass.add ((hF.sub hF').const_smul d⁻¹)).add hAH,?_⟩
  have hTime : ∀ᶠ n in atTop, (r n)^2*s n/2 < 1 := by
    have h := ((hr₀.pow 2).mul hs).div_const 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div] at h
    exact h.eventually (Iio_mem_nhds zero_lt_one)
  have hs' : ∀ᶠ n in atTop, a/2 < s n :=
    hs.eventually (Ioi_mem_nhds (show a/2 < a by linarith only [ha]))
  filter_upwards [hTime,hs'] with n hn hsn
  letI : Fact (0 < L n) := hL₀ n
  rw [dist_eq_norm]
  have hApp := norm_rareCenteredUnitCutoffProbe_sub_approximant (L n) hm (hτ₀ n) (hs₀ n) hd x
  change _ ≤ (16*d/(s n)^2)*((r n)^2*‖physicalHeatVector
    (half_pos (mul_pos (pow_pos (hr n) 2) (hs₀ n))) (torusProjection4 1 (r n • x))‖) at hApp
  refine hApp.trans ?_
  have hHeat' := hHeat (half_pos (mul_pos (pow_pos (hr n) 2) (hs₀ n))) hn.le
    (torusProjection4 1 (r n • x))
  have hH : (r n)^2*‖physicalHeatVector (half_pos (mul_pos (pow_pos (hr n) 2) (hs₀ n)))
      (torusProjection4 1 (r n • x))‖ ≤ 2*B/s n := by
    refine (mul_le_mul_of_nonneg_left hHeat' (sq_nonneg _)).trans_eq ?_
    field_simp [(hr n).ne',(hs₀ n).ne'] <;> ring
  have hS : (a/2)^3 ≤ (s n)^3 := pow_le_pow_left₀ (half_pos ha).le hsn.le 3
  calc
    _ ≤ (16*d/(s n)^2)*(2*B/s n) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = (32*B*d)/(s n)^3 := by field_simp [(hs₀ n).ne'] <;> ring
    _ ≤ (32*B*d)/(a/2)^3 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos ha) 3) hS
    _ = D*d := by dsimp only [D]; field_simp [ha.ne'] <;> ring
    _ ≤ ε := (mul_le_mul_of_nonneg_right (show D ≤ D+1 by linarith) hd.le).trans_eq
      (by dsimp only [d]; field_simp [show D+1 ≠ 0 by positivity])

end FixedMass
