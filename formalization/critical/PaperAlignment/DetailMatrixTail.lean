import PaperAlignment.VaryLayerTail

/-! The projection error in Appendix I is a probability under the original
law. We retain both thresholds independently and take the inner limsup
before sending the first dyadic index to infinity. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology Bands
open scoped ENNReal
attribute [local instance] Critical.fourier_separable

variable {μ : ℕ → Law} {last : ℕ → ℕ} {t : ℝ}

theorem endpoint_exact (ht : 0 < t) (C α ξ N : ℝ) :
    endpoint C t α ξ N =
      C * (Real.exp (-(2*t*α)*N) *
        ((Real.exp (3*ξ*N) + 1 + α*N) * (1-Real.exp (-2*t))⁻¹ +
         ∑' j : ℕ, (j:ℝ) * Real.exp (-2*t)^j)) := by
  have hr := shell_series (Real.exp_pos (-2*t)).le
    (Real.exp_lt_one_iff.mpr (by linarith)) (Real.exp (3*ξ*N)+1+α*N) 1
  rw [one_mul] at hr
  rw [endpoint, ← hr.2, ← hr.1.tsum_mul_left]
  simp only [shell, one_mul, mul_assoc]

private theorem small_sums {d C ε : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ,
      (∑ i ∈ Finset.Ico j k, C*Real.exp (-d*i)) ≤ ε := by
  have hh : Tendsto (fun n : ℕ => Real.exp (-d*n)) atTop (𝓝 0) := by
    simp_rw [mul_comm (-d), Real.exp_nat_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have h := (hh.mul_const ((1-Real.exp (-d))⁻¹)).const_mul C
  rw [zero_mul, mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds he)] with j hj
  intro k
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (finite_band_sum hd _ (fun i hi => (Finset.mem_Ico.mp hi).1)) hC).trans hj

set_option maxHeartbeats 640000 in
theorem LayerBounds.tail_probability (b : LayerBounds μ t last)
    (ht : 0 < t) (hd : Tendsto last atTop atTop)
    (ho : ∀ n, ∀ᵐ y ∂(μ n : Measure Fourier), HasOrder t y)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j => limsup (fun n =>
      (μ n : Measure Fourier).real
        {y | δ < ‖orderSample t y - project (b.α*scale j) ht.le y‖}) atTop)
      atTop (𝓝 0) := by
  let p := fun j n => (μ n : Measure Fourier).real
    {y | δ < ‖orderSample t y - project (b.α*scale j) ht.le y‖}
  have hp (j) : 0 ≤ limsup (p j) atTop := by
    refine le_limsup_of_le (isBoundedUnder_of_eventually_le
      (a := 1) (Eventually.of_forall fun _ => measureReal_le_one)) ?_
    intro r hr
    obtain ⟨n,hn⟩ := hr.exists
    exact measureReal_nonneg.trans hn
  have hc := b.constant
  have hC : 0 ≤ 2*b.C := by linarith
  have hbad := band_bad_bound lawHomeo ScaledLP.BL b.rate_pos b.alpha_pos b.xi_pos b.cost
    (by linarith only [hc] : 0 ≤ b.C)
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp hbad
  have hv := (endpoint_limit b.C ht b.alpha_pos
    (by linarith only [b.margin,b.xi_pos] : 3*b.ξ < 2*t*b.α)).comp hd
  have hu := ((scale_exp_tendsto b.rate_pos).comp hd).const_mul b.C
  rw [mul_zero] at hu
  have hh := ((scale_tendsto.comp hd).const_mul_atTop b.alpha_pos).eventually
    (eventually_ge_atTop (1:ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ' : 0 < δ^2/2 := by positivity
  filter_upwards [b.comparison,eventually_ge_atTop k₀,
    small_sums b.rate_pos hC (half_pos (half_pos hε)),
    small_sums (sub_pos.mpr b.margin) hC hδ'] with j hj hj₀ hprob henergy
  change dist (limsup (p j) atTop) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp j)]
  refine lt_of_le_of_lt (limsup_le_of_le
    (isCoboundedUnder_le_of_le _ (x := 0) (fun _ => measureReal_nonneg)) ?_) (half_lt_self hε)
  filter_upwards [hj,hh,hd.eventually (eventually_ge_atTop j),b.terminal,
    hv.eventually (ge_mem_nhds hδ'),hu.eventually (ge_mem_nhds (half_pos (half_pos hε)))]
    with n hn hn' hlast hterm he hr
  let S := Finset.Ico j (last n)
  let E := fun k => {y : Fourier | bad b.α b.ξ k y}
  let D := {y : Fourier | ¬HS b.C b.ξ (scale (last n)) y} ∪ {y | ¬HasOrder t y}
  have hD : (μ n : Measure Fourier).real D ≤ ε/2/2 := by
    refine (measureReal_union_le _ _).trans ?_
    rw [Measure.real,Measure.real,ae_iff.mp (ho n),ENNReal.toReal_zero,add_zero]
    exact hterm.trans hr
  have hE : (μ n : Measure Fourier).real (⋃ k ∈ S, E k) ≤ ε/2/2 := by
    refine (measureReal_biUnion_finset_le S E).trans ((Finset.sum_le_sum ?_).trans (hprob _))
    intro k hk
    obtain ⟨ρ,hρ,hh⟩ := hn k hk
    exact h₀ k (hj₀.trans (Finset.mem_Ico.mp hk).1) _ ρ hρ hh
  have hs : {y | δ < ‖orderSample t y - project (b.α*scale j) ht.le y‖} ⊆
      D ∪ ⋃ k ∈ S, E k := by
    intro y hy
    refine Classical.byContradiction ?_
    intro hb
    have hsplit : y ∉ D ∧ ∀ k ∈ S, y ∉ E k := by
      simpa only [Set.mem_union,Set.mem_iUnion,not_or,not_exists] using hb
    have hgood : HS b.C b.ξ (scale (last n)) y :=
      Classical.byContradiction fun h => hsplit.1 (Or.inl h)
    have hyo : HasOrder t y := Classical.byContradiction fun h => hsplit.1 (Or.inr h)
    have hx := order_compatible hyo
    have ht' := (finite_tail ht.le _ _ (by linarith only [hc] : 4 ≤ 2*b.C)
      (sub_pos.mpr b.margin) hx hlast hsplit.2).trans
      (add_le_add ((endpoint_bound ht.le _ _ ht hn' hx hgood).trans he) (henergy _))
    rw [dist_eq_norm,add_halves] at ht'
    exact (not_lt_of_ge ht') (pow_lt_pow_left₀ hy hδ.le (by decide : (2:ℕ) ≠ 0))
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add hD hE).trans_eq (add_halves _)))

end Critical.VaryEndpoint
