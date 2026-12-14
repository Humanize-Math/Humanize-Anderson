import FixedMass.RareCenteredPhysicalProbeLimit
import FixedMass.RareRayleighLimitPairings
import FixedMass.RareHeatTestEquation
import FixedMass.RareWeakGradientClosure

/-! The limiting cutoff heat probe is the Laplacian plus the actual
free correction applied to the Euclidean heat probe, tested weakly. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem rare_ordinary_heat_probe_pair {s : ℝ} (hs : 0 < s) (x : Coordinates 4)
    (u : EuclideanRealL2) (hu : ⇑u =ᵐ[volume] fun z ↦ euclideanHeat4 s (x-z))
    {k : Coordinates 4 → ℝ} (hk : MemLp k 2 volume) :
    ⟪hk.toLp k,u⟫_ℝ = rareScaledHeatFn s k x := by
  rw [← rareL2_test_pairing u hk,← rareEuclideanHeat_integral_scaled hs]
  exact integral_congr_ae (hu.mono fun z hz ↦ congrArg (fun a : ℝ ↦ a*k z) hz)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
theorem rareCenteredUnitCutoffProbe_limit_weak_tests (L τ s : ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hτ₀ : ∀ n, 0 < τ n) (hs₀ : ∀ n, 0 < s n) {m t a : ℝ}
    (hm : 0 < m) (ht : 0 < t) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hτ : Tendsto (fun n ↦ (L n)^2*τ n) atTop (𝓝 t)) (hs : Tendsto s atTop (𝓝 a))
    (x : Coordinates 4) (p f : EuclideanRealL2)
    (hP : Tendsto (fun n ↦ @rareCenteredUnitCutoffProbe (L n) (hL₀ n) m (τ n) (s n)
      hm (hτ₀ n) (hs₀ n) x) atTop (𝓝 p))
    (hF : Tendsto (fun n ↦ @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n) (hs₀ n) x) atTop (𝓝 f))
    (hFCoe : ⇑f =ᵐ[volume] fun z ↦ euclideanHeat4 a (x-z)) :
    ∀ k : RareWeakPDETest,
      ⟪k.asLp,p⟫_ℝ = ⟪k.negativeLaplacianAsLp,f⟫_ℝ + ⟪k.asLp,rareEuclideanCorrection ht f⟫_ℝ := by
  intro k
  let r (n : ℕ) := (L n)⁻¹
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (hL₀ n).out
  let q (n : ℕ) := (L n)^2*τ n
  let c (n : ℕ) := m/(L n)^2
  have hq (n : ℕ) : 0 < q n := mul_pos (sq_pos_of_pos (hL₀ n).out) (hτ₀ n)
  have hc (n : ℕ) : 0 < c n := div_pos hm (sq_pos_of_pos (hL₀ n).out)
  let A (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusCorrection (L n) (c n) (q n) (hL₀ n) (hc n) (hq n))
  let H (n : ℕ) := @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n) (hs₀ n) x
  let P (n : ℕ) := @rareCenteredUnitCutoffProbe (L n) (hL₀ n) m (τ n) (s n) hm (hτ₀ n) (hs₀ n) x
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hc₀ : Tendsto c atTop (𝓝 0) := by
    have h := (hr₀.pow 2).const_mul m
    simpa only [c,r,inv_pow,← div_eq_mul_inv,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using h
  have hA₁ : ∀ᶠ n in atTop, ‖A n‖ ≤ (t/2)⁻¹ := by
    filter_upwards [hτ.eventually (Ioi_mem_nhds (show t/2 < t by linarith only [ht]))] with n hn
    letI : Fact (0 < L n) := hL₀ n
    refine (rareCenteredRealize_norm_le _).trans ((torusFourierMultiplier_norm_le _ _ _).trans ?_)
    exact inv_anti₀ (half_pos ht) hn.le
  have hAH : Tendsto (fun n ↦ ⟪k.asLp,A n (H n)⟫_ℝ) atTop
      (𝓝 ⟪k.asLp,rareEuclideanCorrection ht f⟫_ℝ) :=
    tendsto_rareWeakOperator_moving_inner A (rareEuclideanCorrection ht) hA₁
      (fun u v ↦ tendsto_const_nhds.inner (tendsto_rareCenteredCorrection L c q hL₀ hc hq ht hL hc₀ hτ v))
      (fun _ ↦ k.asLp) H k.asLp f tendsto_const_nhds hF
  have hMass : Tendsto (fun n ↦ (m*(r n)^2) • H n) atTop (𝓝 (0 : EuclideanRealL2)) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_smul] using
      (((hr₀.pow 2).const_mul m).smul hF)
  obtain ⟨B,hB,hHeat⟩ := exists_physicalHeatVector_norm_le_inverse
  let D := 256*B/a^3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let F₀ := rareScaledHeatFn a k.value x
  let Q := ⟪k.asLp,rareEuclideanCorrection ht f⟫_ℝ
  have hF₀ : ⟪k.asLp,f⟫_ℝ = F₀ := rare_ordinary_heat_probe_pair ha x f hFCoe _
  have hLap : ⟪k.negativeLaplacianAsLp,f⟫_ℝ = rareScaledHeatFn a k.negativeLaplacian x :=
    rare_ordinary_heat_probe_pair ha x f hFCoe _
  have hTest (d : ℝ) (hd : 0 < d) :
      |⟪k.asLp,p⟫_ℝ-(d⁻¹*(F₀-rareScaledHeatFn (a+d) k.value x)+Q)| ≤ ‖k.asLp‖*D*d := by
    let H' (n : ℕ) := @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n+d) (add_pos (hs₀ n) hd) x
    obtain ⟨f',hF'Coe,hF'⟩ := exists_tendsto_rareCenteredUnitHeatVector L (fun n ↦ s n+d) hL₀
      (fun n ↦ add_pos (hs₀ n) hd) (add_pos ha hd) hL (hs.add_const d) x
    let Ap (n : ℕ) := (m*(r n)^2) • H n+d⁻¹ • (H n-H' n)+A n (H n)
    have hPairMass : Tendsto (fun n ↦ ⟪k.asLp,(m*(r n)^2) • H n⟫_ℝ) atTop (𝓝 0) := by
      simpa only [inner_zero_right] using (tendsto_const_nhds (x := k.asLp)).inner hMass
    have hPair : Tendsto (fun n ↦ ⟪k.asLp,Ap n⟫_ℝ) atTop
        (𝓝 (d⁻¹*(F₀-rareScaledHeatFn (a+d) k.value x)+Q)) := by
      have hF₁ : ⟪k.asLp,f'⟫_ℝ = rareScaledHeatFn (a+d) k.value x :=
        rare_ordinary_heat_probe_pair (add_pos ha hd) x f' hF'Coe _
      have h := hPairMass.add ((((tendsto_const_nhds (x := k.asLp)).inner hF).sub
        ((tendsto_const_nhds (x := k.asLp)).inner hF')).const_mul d⁻¹) |>.add hAH
      simpa only [Ap,inner_add_right,real_inner_smul_right,inner_sub_right,hF₀,hF₁,zero_add,Q] using h
    apply le_of_tendsto ((((tendsto_const_nhds (x := k.asLp)).inner hP).sub hPair).abs)
    have hTime : ∀ᶠ n in atTop, (r n)^2*s n/2 < 1 := by
      have h := ((hr₀.pow 2).mul hs).div_const 2
      rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div] at h
      exact h.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hTime,hs.eventually (Ioi_mem_nhds (show a/2 < a by linarith only [ha]))] with n hn hs'
    letI : Fact (0 < L n) := hL₀ n
    have hApp := norm_rareCenteredUnitCutoffProbe_sub_approximant (L n) hm (hτ₀ n) (hs₀ n) hd x
    change ‖P n-Ap n‖ ≤ (16*d/(s n)^2)*((r n)^2*‖physicalHeatVector
      (half_pos (mul_pos (pow_pos (hr n) 2) (hs₀ n))) (torusProjection4 1 (r n • x))‖) at hApp
    have hHeat' := hHeat (half_pos (mul_pos (pow_pos (hr n) 2) (hs₀ n))) hn.le
      (torusProjection4 1 (r n • x))
    have hH : (r n)^2*‖physicalHeatVector (half_pos (mul_pos (pow_pos (hr n) 2) (hs₀ n)))
        (torusProjection4 1 (r n • x))‖ ≤ 2*B/s n := by
      refine (mul_le_mul_of_nonneg_left hHeat' (sq_nonneg _)).trans_eq ?_
      field_simp [(hr n).ne',(hs₀ n).ne'] <;> ring
    have hS : (a/2)^3 ≤ (s n)^3 := pow_le_pow_left₀ (half_pos ha).le hs'.le 3
    have hNorm : ‖P n-Ap n‖ ≤ D*d := calc
      _ ≤ (16*d/(s n)^2)*(2*B/s n) := hApp.trans (mul_le_mul_of_nonneg_left hH (by positivity))
      _ = (32*B*d)/(s n)^3 := by field_simp [(hs₀ n).ne'] <;> ring
      _ ≤ (32*B*d)/(a/2)^3 := div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos ha) 3) hS
      _ = _ := by dsimp only [D]; field_simp [ha.ne'] <;> ring
    rw [← inner_sub_right,← Real.norm_eq_abs]
    exact (norm_inner_le_norm k.asLp (P n-Ap n)).trans
      ((mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hSlope : Tendsto
      (fun d : ℝ ↦ d⁻¹*(F₀-rareScaledHeatFn (a+d) k.value x)) (𝓝[>] (0:ℝ))
      (𝓝 (rareScaledHeatFn a k.negativeLaplacian x)) := by
    have h := (rareScaledHeatFn_hasDerivAt_test k ha x).tendsto_slope_zero_right.neg
    simpa only [neg_neg,F₀,smul_eq_mul,neg_mul,← mul_neg,neg_sub] using h
  have hLim := ((tendsto_const_nhds (x := ⟪k.asLp,p⟫_ℝ)).sub (hSlope.add_const Q)).abs
  have hZero : Tendsto (fun d : ℝ ↦ ‖k.asLp‖*D*d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun d : ℝ ↦ d) (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul (‖k.asLp‖*D)
  have hPos : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  have h := le_of_tendsto_of_tendsto hLim hZero (hPos.mono hTest)
  rw [← hLap] at h
  have hEq := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  exact sub_eq_zero.mp hEq

end FixedMass
