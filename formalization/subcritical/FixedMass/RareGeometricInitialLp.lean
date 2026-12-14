import FixedMass.RareSeriesWeakEquation

/-! Geometrically bounded approximants with a geometric L² error give
an exponent strictly larger than two. The proof sums a square-error
majorant on the geometric levels of the limiting function. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem memLp_of_geometric_L2_approximation
    (u : EuclideanRealL2) (w : ℕ → EuclideanRealL2) {B A d θ δ : ℝ}
    (hB : 0 < B) (_hA : 0 ≤ A) (hd : 1 < d) (hθ : 0 ≤ θ)
    (hδ : 0 < δ) (hGeo : d^δ*θ < 1)
    (hApprox : ∀ n : ℕ, ‖u-w n‖^2 ≤ A*θ^n)
    (hBound : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖w n x‖ ≤ B*d^n) :
    MemLp (⇑u) (ENNReal.ofReal (2+δ)) volume := by
  have hd₀ : 0 < d := zero_lt_one.trans hd
  let C := 4*(2*B*d)^δ
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  let F (n : ℕ) (x : Coordinates 4) := (C*(d^δ)^n)*((u-w n) x)^2
  have hF₀ (n : ℕ) (x : Coordinates 4) : 0 ≤ F n x :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (Real.rpow_nonneg hd₀.le _) _)) (sq_nonneg _)
  have hF (n : ℕ) : Integrable (F n) := (rareEuclideanL2_integrable_sq (u-w n)).const_mul _
  have hN (n : ℕ) : (∫ x,‖F n x‖) ≤ (C*A)*(d^δ*θ)^n := by
    simp_rw [Real.norm_of_nonneg (hF₀ n _)]
    change (∫ x,(C*(d^δ)^n)*((u-w n) x)^2) ≤ _
    rw [integral_const_mul,rareL2_integral_sq]
    refine (mul_le_mul_of_nonneg_left (hApprox n)
      (mul_nonneg hC (pow_nonneg (Real.rpow_nonneg hd₀.le _) _))).trans_eq ?_
    rw [mul_pow]
    ring
  have hSeries : Summable (fun n => ∫ x,‖F n x‖) := by
    have hMaj := (summable_geometric_of_lt_one (mul_nonneg (Real.rpow_nonneg hd₀.le _) hθ) hGeo).mul_left (C*A)
    exact hMaj.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hN
  obtain ⟨hI,hSumm⟩ := integrable_rare_series_and_ae_summable_of_integral_norms F hF hSeries
  have hDiff (n : ℕ) : (⇑(u-w n)) =ᵐ[(volume : Measure (Coordinates 4))]
      fun x => u x-w n x := Lp.coeFn_sub u (w n)
  have hDom : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖u x‖ ^ (2+δ) ≤
      (2*B)^δ*(u x)^2+(∑' n, F n x) := by
    filter_upwards [hSumm,ae_all_iff.2 hBound,ae_all_iff.2 hDiff] with x hx hBx hDx
    have hFs : Summable (fun n => F n x) := by
      simpa only [Real.norm_of_nonneg (hF₀ _ _)] using hx
    have hFsum : 0 ≤ ∑' n, F n x := tsum_nonneg fun n => hF₀ n x
    let z := ‖u x‖
    have hz : 0 ≤ z := norm_nonneg _
    by_cases hz₀ : z = 0
    · rw [show ‖u x‖ = 0 from hz₀,Real.zero_rpow (by positivity : 2+δ ≠ 0)]
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) hFsum
    have hz' : 0 < z := lt_of_le_of_ne hz (Ne.symm (show z ≠ 0 from hz₀))
    have hzPow : ‖u x‖ ^ (2+δ) = z^δ*z^2 := by
      rw [← Real.rpow_natCast z 2,← Real.rpow_add hz']
      change z^(2+δ) = z^(δ+((2 : ℕ) : ℝ))
      rw [Nat.cast_ofNat,add_comm]
    by_cases hSmall : z ≤ 2*B
    · rw [hzPow,show z^2 = (u x)^2 by simp only [z,Real.norm_eq_abs,sq_abs]]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hz hSmall hδ.le) (sq_nonneg _)).trans
        (le_add_of_nonneg_right hFsum)
    have hEx : ∃ n : ℕ, z ≤ 2*B*d^n := by
      have hT := (tendsto_pow_atTop_atTop_of_one_lt hd).const_mul_atTop (by positivity : 0 < 2*B)
      exact (hT.eventually (eventually_ge_atTop z)).exists
    have hZero : Nat.find hEx ≠ 0 := by
      intro he
      exact hSmall (by simpa only [he,pow_zero,mul_one] using Nat.find_spec hEx)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hZero
    have hn' : Nat.find hEx = n+1 := hn
    have hUpper : z ≤ 2*B*d^(n+1) := hn' ▸ Nat.find_spec hEx
    have hLower : 2*B*d^n < z := lt_of_not_ge
      (Nat.find_min hEx (by rw [hn']; exact Nat.lt_succ_self n))
    have hTri : z ≤ ‖u x-w n x‖+‖w n x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u x-w n x) (w n x)
    have hzSq : z^2 ≤ 4*((u-w n) x)^2 := by
      have h := pow_le_pow_left₀ hz (by linarith only [hLower,hTri,hBx n] :
        z ≤ 2*‖u x-w n x‖) 2
      rw [hDx n]
      rw [mul_pow,Real.norm_eq_abs,sq_abs,show (2 : ℝ)^2=4 by norm_num] at h
      exact h
    have hScale : (2*B*d^(n+1))^δ = (2*B*d)^δ*(d^δ)^n := by
      rw [pow_succ',← mul_assoc,Real.mul_rpow (by positivity) (pow_nonneg hd₀.le _),
        Real.rpow_pow_comm hd₀.le]
    have hδZ : z^δ ≤ (2*B*d)^δ*(d^δ)^n := by
      rw [← hScale]
      exact Real.rpow_le_rpow hz hUpper hδ.le
    have hPoint : ‖u x‖ ^ (2+δ) ≤ F n x := by
      rw [hzPow]
      refine (mul_le_mul hδZ hzSq (sq_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg (Real.rpow_nonneg hd₀.le _) _))).trans_eq ?_
      dsimp only [F,C]
      ring
    exact hPoint.trans ((hFs.le_tsum n (fun i _ => hF₀ i x)).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))))
  have hP : 0 < 2+δ := by positivity
  apply (integrable_norm_rpow_iff (Lp.memLp u).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hP).ne' ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hP.le]
  refine (hI.const_mul 1 |>.add ((rareEuclideanL2_integrable_sq u).const_mul ((2*B)^δ))).mono'
    ((Real.continuous_rpow_const hP.le).comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable.norm)
    (hDom.mono fun x hx => ?_)
  change ‖‖u x‖ ^ (2+δ)‖ ≤ 1*(∑' n,F n x)+(2*B)^δ*(u x)^2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]
  exact hx.trans_eq (add_comm _ _)

end FixedMass
