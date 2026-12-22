import Critical.Observable

/-!
# Deterministic size of the mass readout

In §14 the observation scale is r = exp(-bN), the cap is d = exp(-βN),
and the damping parameter is z = exp(-ιN). The exponent ι is independent
of β since it may have to be decreased after the activation rate is fixed.
-/

noncomputable section
namespace Critical.Readout
open Filter Topology
set_option maxHeartbeats 550000

/-- One dyadic cutoff. The constant mode of K_d is evaluated at mass one. -/
structure Parameters (p : Data) (n : ℕ) (H b β ι N : ℝ) : Prop where
  order : p.n = n
  time : p.b = β*N
  radius : p.r = Real.exp (-b*N)
  step : p.m = Real.exp (-ι*N) / Real.exp (-β*N)^2
  kernel : p.K = 1 - Real.exp (-(Real.exp (-β*N)^2))
  massNorm : ‖p.D₀‖ ≤ H / Real.exp (-β*N)^2
  smoothing : p.C ≤ H / p.r^16

/-- Fixed choices for the entire tail of dyadic cutoffs. The exponent in
the last strict inequality accounts for smoothing, K⁻² and the inverses. -/
structure Budget (data : ℕ → Data) (c : ℝ) where
  b : ℝ
  β : ℝ
  ι : ℝ
  H : ℝ
  n : ℕ
  positive : 0 < ι
  damping : ι < β
  intermediate : β < b
  nonneg : 0 ≤ H
  margin : 16*b + 4*β + 4*ι < c/2
  physical : ∀ᶠ j in atTop, Parameters (data j) n H b β ι (scale j)

namespace Parameters
variable {p : Data} {n : ℕ} {H b β ι N : ℝ}

theorem kernel_bounds {u : ℝ} (hu : 0 < u) (hs : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ u := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-u)]⟩
  have hl : Real.exp (-u) ≤ 1 - u/2 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (by linarith))
    nlinarith
  linarith

private theorem nodes_bound {d z Q : ℝ} (hd : 0 < d) (hz : 0 < z) (hz' : z ≤ 1)
    (hr : p.r^2 ≤ 1) (hm : p.m = z / d^2) (hM : p.M ≤ Q / d^2) :
    p.sampleBound ≤ Real.exp 1 * (1+Q^2) * (d^2/z^3) ∧
    p.sampleLip ≤ Real.exp 1 * Q^4 / z^4 := by
  have ha : p.A = d^2 / z := by rw [Data.A, hm, inv_div]
  have hab : p.A * p.B ≤ Q^2 / z^2 := by
    rw [ha,Data.B,hm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ p.Mpos.le hM 2)
        (by positivity : 0 ≤ z / d^2)) (by positivity : 0 ≤ d^2 / z)) ?_
    exact le_of_eq (by field_simp; ring)
  have he := Real.exp_le_exp.mpr hr
  have hq : 1 ≤ 1 / z^2 := by
    rw [le_div_iff₀ (by positivity : 0 < z^2),one_mul]
    nlinarith
  constructor
  · rw [Data.sampleBound, show p.A+p.A^2*p.B = p.A*(1+p.A*p.B) by ring]
    have h₀ : 0 ≤ p.A := ha.symm ▸ (by positivity : 0 ≤ d^2 / z)
    refine le_trans (mul_le_mul he (mul_le_mul_of_nonneg_left (add_le_add hq hab) h₀)
      (by unfold Data.A Data.B; have := p.mpos; positivity) (Real.exp_pos _).le) ?_
    rw [ha]
    exact le_of_eq (by field_simp; ring)
  · rw [Data.sampleLip,← mul_pow]
    refine le_trans (mul_le_mul he
      (pow_le_pow_left₀ (by unfold Data.A Data.B; have := p.mpos; positivity) hab 2)
        (sq_nonneg _) (Real.exp_pos _).le) ?_
    exact le_of_eq (by field_simp; ring)

/-- Cancellation of the d factors in the Lipschitz bound is essential
before estimating the cost of the exterior smoothing. -/
theorem samples (h : Parameters p n H b β ι N) (hb : 0 ≤ b) (hi : 0 ≤ ι) (hN : 0 ≤ N) :
    p.sampleBound ≤ Real.exp 1 * (1+(H+(n:ℝ)+1)^2) * Real.exp ((3*ι-2*β)*N) ∧
    p.sampleLip ≤ Real.exp 1 * (H+(n:ℝ)+1)^4 * Real.exp (4*ι*N) := by
  have hr : p.r^2 ≤ 1 := by
    rw [h.radius,← Real.exp_nat_mul,Real.exp_le_one_iff]
    push_cast
    nlinarith
  have hz : Real.exp (-ι*N) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hm : p.M ≤ (H+(n:ℝ)+1) / Real.exp (-β*N)^2 := by
    rw [Data.M,h.order,h.step,add_assoc H,add_div]
    refine add_le_add h.massNorm ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hz)
      (by positivity)
  obtain ⟨h₁,h₂⟩ := nodes_bound (Real.exp_pos _) (Real.exp_pos _) hz hr h.step hm
  constructor
  · refine h₁.trans_eq ?_
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_sub]
    push_cast
    ring_nf
  · refine h₂.trans_eq ?_
    rw [← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
    push_cast
    ring_nf

theorem normalization (h : Parameters p n H b β ι N) (hβ : 0 ≤ β) (hN : 0 ≤ N) :
    (p.K⁻¹)^2 ≤ 4 * Real.exp (4*β*N) ∧ |p.K| ≤ 1 := by
  have hd : Real.exp (-β*N)^2 ≤ 1 := by
    rw [← Real.exp_nat_mul,Real.exp_le_one_iff]
    push_cast
    nlinarith
  obtain ⟨hk,hu⟩ := kernel_bounds (by positivity) hd
  rw [← h.kernel] at hk hu
  have hp := lt_of_lt_of_le (by positivity) hk
  refine ⟨?_, (abs_of_pos hp).trans_le (hu.trans hd)⟩
  have hr : p.K⁻¹ ≤ 2 / Real.exp (-β*N)^2 := by
    rw [← one_div,div_le_div_iff₀ hp (by positivity)]
    linarith
  refine (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hr 2).trans_eq ?_
  rw [div_pow,← pow_mul,← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
  push_cast
  ring_nf

theorem gain_le (h : Parameters p n H b β ι N) (hβ : 0 ≤ β) (hN : 0 ≤ N) :
    gain p.b p.K ≤ (β*N)^(1/4:ℝ) * (4*Real.exp (4*β*N)) := by
  rw [gain,h.time,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (β*N)^(1/4:ℝ)),
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.normalization hβ hN).1 (by positivity)


/-- Explicit constants with the same exponential majorant for the two
norms. No control on the data at smaller cutoffs is needed. -/
theorem growth (h : Parameters p n H b β ι N) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hi : 0 ≤ ι) (hN : 0 ≤ N) :
    p.supBound ≤ (4*(weightSum n*(Real.exp 1*(1+(H+(n:ℝ)+1)^2))+1)) *
      (β*N)^(1/4:ℝ) * Real.exp ((16*b+4*β+4*ι)*N) ∧
    p.lipBound ≤ (4*weightSum n*(Real.exp 1*(H+(n:ℝ)+1)^4)*H) *
      (β*N)^(1/4:ℝ) * Real.exp ((16*b+4*β+4*ι)*N) := by
  obtain ⟨hs,hl⟩ := h.samples hb hi hN
  have hw : 0 ≤ weightSum n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg := h.gain_le hβ hN
  have hwg := mul_le_mul_of_nonneg_right hg hw
  have hc : p.C ≤ H*Real.exp (16*b*N) := by
    refine h.smoothing.trans_eq ?_
    rw [h.radius,← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
    push_cast
    ring_nf
  constructor
  · have hs' := hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith : 3*ι-2*β ≤ 16*b+4*ι) hN))
        (by positivity))
    have hk := (h.normalization hβ hN).2.trans
      (Real.one_le_exp (by positivity : 0 ≤ (16*b+4*ι)*N))
    rw [Data.supBound,h.order]
    have h₀ : 0 ≤ p.sampleBound := by unfold Data.sampleBound Data.A Data.B; have := p.mpos; positivity
    refine (mul_le_mul hg
      (add_le_add (mul_le_mul_of_nonneg_left hs' hw) hk) (by positivity) (by positivity)).trans_eq ?_
    rw [show (16*b+4*β+4*ι)*N = 4*β*N + (16*b+4*ι)*N by ring,Real.exp_add]
    ring
  · rw [Data.lipBound,h.order]
    have h₀ : 0 ≤ p.sampleLip := by unfold Data.sampleLip; positivity
    refine (mul_le_mul (mul_le_mul hwg hl h₀ (by positivity)) hc p.Cpos (by positivity)).trans_eq ?_
    rw [show (16*b+4*β+4*ι)*N = 4*β*N + 4*ι*N + 16*b*N by ring,Real.exp_add,Real.exp_add]
    ring

end Parameters


/-- A fixed polynomial factor consumes any strictly positive margin. -/
theorem absorb_quarter {β a s : ℝ} (hβ : 0 ≤ β) (ha : a < s) (C : ℝ) :
    ∀ᶠ j in atTop, C * (β*scale j)^(1/4:ℝ) * Real.exp (a*scale j) ≤
      Real.exp (s*scale j) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/4:ℝ)
    (s-a) (sub_pos.mpr ha)).comp scale_tendsto).const_mul (C*β^(1/4:ℝ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  rw [Real.mul_rpow hβ (scale_pos j).le]
  have hl : C * (β^(1/4:ℝ) * scale j^(1/4:ℝ)) ≤
      Real.exp ((s-a)*scale j) := by
    rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg,← neg_mul]
    simpa only [Function.comp_apply,mul_assoc] using le_of_lt hj
  refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

theorem Budget.sizes {data : ℕ → Data} {c : ℝ} (u : Budget data c) :
    ∀ᶠ j in atTop, (data j).supBound ≤ Real.exp (c*scale j/2) ∧
      (data j).lipBound ≤ Real.exp (c*scale j/2) := by
  have hβ := (u.positive.trans u.damping).le
  have hb := hβ.trans u.intermediate.le
  filter_upwards [u.physical,
    absorb_quarter hβ u.margin (4*(weightSum u.n*(Real.exp 1*(1+(u.H+(u.n:ℝ)+1)^2))+1)),
    absorb_quarter hβ u.margin (4*weightSum u.n*(Real.exp 1*(u.H+(u.n:ℝ)+1)^4)*u.H)]
      with j h hs hl
  obtain ⟨h₁,h₂⟩ := h.growth hb hβ u.positive.le (scale_pos j).le
  rw [show c*scale j/2 = c/2*scale j by ring]
  exact ⟨h₁.trans hs,h₂.trans hl⟩

end Critical.Readout
