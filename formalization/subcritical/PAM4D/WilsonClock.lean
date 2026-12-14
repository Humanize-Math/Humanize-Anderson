import PAM4D.Contraction
import PAM4D.PhysicalPropagatorTerminal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Physical heat time and the Wilson clock

The inverse Wilson clock recovers the actual space scale and the two
Jacobian factors used in the connector estimates.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace PAM4D

def wilsonShortEnd (ε ρ : ℝ) : ℝ := Real.log (ρ / ε)

def wilsonFullEnd (ε ρ γ : ℝ) : ℝ := wilsonShortEnd ε ρ + 2 * γ * Real.exp (-ρ ^ 2 / 2)

def wilsonHeatTime (ε ρ γ t : ℝ) : ℝ :=
  if t ≤ wilsonShortEnd ε ρ then ε ^ 2 * Real.exp (2 * t)
  else -2 * Real.log ((wilsonFullEnd ε ρ γ - t) / (2 * γ))

private theorem wilsonTailArg_lt_base {ε ρ γ t : ℝ} (hγ : 0 < γ) (ht : wilsonShortEnd ε ρ < t) :
    (wilsonFullEnd ε ρ γ - t) / (2 * γ) < Real.exp (-ρ ^ 2 / 2) := by
  apply (div_lt_iff₀ (by positivity)).mpr
  unfold wilsonFullEnd
  linarith only [ht, show Real.exp (-ρ ^ 2 / 2) * (2 * γ) = 2 * γ * Real.exp (-ρ ^ 2 / 2) by ring]

private theorem wilsonTailArg_pos {ε ρ γ t : ℝ} (hγ : 0 < γ) (ht : t < wilsonFullEnd ε ρ γ) :
    0 < (wilsonFullEnd ε ρ γ - t) / (2 * γ) := div_pos (sub_pos.mpr ht) (by positivity)

theorem wilsonHeatTime_tail_gt {ε ρ γ t : ℝ} (hγ : 0 < γ)
    (hshort : wilsonShortEnd ε ρ < t) (hfull : t < wilsonFullEnd ε ρ γ) :
    ρ ^ 2 < wilsonHeatTime ε ρ γ t := by
  rw [wilsonHeatTime, if_neg (not_le_of_gt hshort)]
  have h := Real.log_lt_log (wilsonTailArg_pos hγ hfull) (wilsonTailArg_lt_base hγ hshort)
  rw [Real.log_exp] at h
  linarith

theorem wilsonRadius_heatTime {ε ρ γ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ)
    (ht : t < wilsonFullEnd ε ρ γ) : wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t) = ε * Real.exp t := by
  have hExp : Real.exp (wilsonShortEnd ε ρ) = ρ / ε := Real.exp_log (div_pos hρ hε)
  have hEnd : ε * Real.exp (wilsonShortEnd ε ρ) = ρ := by rw [hExp, mul_div_cancel₀ _ hε.ne']
  by_cases hh : t ≤ wilsonShortEnd ε ρ
  · rw [wilsonHeatTime, if_pos hh, wilsonRadius]
    have hR : ε * Real.exp t ≤ ρ := by
      rw [← hEnd]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hε.le
    have he : ε ^ 2 * Real.exp (2 * t) = (ε * Real.exp t) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    rw [he, if_pos (pow_le_pow_left₀ (by positivity) hR 2), Real.sqrt_sq (by positivity)]
  · have hh' := lt_of_not_ge hh
    rw [wilsonRadius, if_neg (not_le_of_gt (wilsonHeatTime_tail_gt hγ hh' ht))]
    rw [wilsonTailRadius, wilsonHeatTime, if_neg hh]
    have hExpTail : Real.exp (-(-2 * Real.log ((wilsonFullEnd ε ρ γ - t) / (2 * γ))) / 2) =
        (wilsonFullEnd ε ρ γ - t) / (2 * γ) := by
      rw [show ∀ x : ℝ, -(-2 * x) / 2 = x from fun x ↦ by ring, Real.exp_log (wilsonTailArg_pos hγ ht)]
    rw [hExpTail]
    have hAlg : 2 * γ * (Real.exp (-ρ ^ 2 / 2) - (wilsonFullEnd ε ρ γ - t) / (2 * γ)) =
        t - wilsonShortEnd ε ρ := by unfold wilsonFullEnd; field_simp; ring
    rw [hAlg]
    calc
      _ = (ε * Real.exp (wilsonShortEnd ε ρ)) * Real.exp (t - wilsonShortEnd ε ρ) := by rw [hEnd]
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem wilsonHeatTime_hasDerivAt {ε ρ γ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ) :
    HasDerivAt (wilsonHeatTime ε ρ γ) (wilsonClockJacobian ρ γ (wilsonHeatTime ε ρ γ t)) t := by
  rcases lt_or_gt_of_ne hcorner with hh | hh
  · have hs : wilsonHeatTime ε ρ γ t ≤ ρ ^ 2 := by
      have he : Real.exp (wilsonShortEnd ε ρ) = ρ / ε := Real.exp_log (div_pos hρ hε)
      have hR := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh.le) hε.le
      rw [he, mul_div_cancel₀ _ hε.ne'] at hR
      rw [wilsonHeatTime, if_pos hh.le, show ε ^ 2 * Real.exp (2 * t) = (ε * Real.exp t) ^ 2 by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hR 2
    rw [wilsonClockJacobian, if_pos hs, wilsonHeatTime, if_pos hh.le]
    have h := (((hasDerivAt_id t).const_mul (2 : ℝ)).exp.const_mul (ε ^ 2))
    have h' : HasDerivAt (fun v ↦ ε ^ 2 * Real.exp (2 * v)) (2 * (ε ^ 2 * Real.exp (2 * t))) t := by
      convert h using 1
      simp only [id_eq, mul_one]
      ring
    apply h'.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hh] with v hv
    simp only [wilsonHeatTime, if_pos (le_of_lt (show v < wilsonShortEnd ε ρ from hv))]
  · rw [wilsonClockJacobian, if_neg (not_le_of_gt (wilsonHeatTime_tail_gt hγ hh ht)), wilsonHeatTime, if_neg (not_le_of_gt hh)]
    let a (v : ℝ) := (wilsonFullEnd ε ρ γ - v) / (2 * γ)
    have ha : HasDerivAt a (-(2 * γ)⁻¹) t := by
      simpa only [a, zero_sub, neg_div, one_div, id_eq] using
        ((hasDerivAt_const t (wilsonFullEnd ε ρ γ)).sub (hasDerivAt_id t)).div_const (2 * γ)
    have hap : 0 < a t := wilsonTailArg_pos hγ ht
    have hlog := (ha.log hap.ne').const_mul (-2 : ℝ)
    have hEq : -2 * (-(2 * γ)⁻¹ / a t) = γ⁻¹ * Real.exp ((-2 * Real.log (a t)) / 2) := by
      rw [show (-2 * Real.log (a t)) / 2 = -(Real.log (a t)) by ring,
        Real.exp_neg, Real.exp_log hap]
      field_simp
      ring
    rw [hEq] at hlog
    refine hlog.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hh] with v hv
    simp only [wilsonHeatTime, if_neg (not_le_of_gt (show wilsonShortEnd ε ρ < v from hv)), a]

theorem wilsonHeatTime_tendsto_terminal (ε ρ γ : ℝ) (hγ : 0 < γ) :
    Tendsto (wilsonHeatTime ε ρ γ) (𝓝[<] (wilsonFullEnd ε ρ γ)) atTop := by
  let T := wilsonFullEnd ε ρ γ
  let a (v : ℝ) := (T - v) / (2 * γ)
  have ha : Continuous a := (continuous_const.sub continuous_id).div_const _
  have hArg : Tendsto a (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := ha.continuousAt (x := T) |>.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] T ≤ 𝓝 T)
      simpa only [a, sub_self, zero_div] using h
    · have h : ∀ᶠ v in 𝓝[<] T, v ∈ Iio T := self_mem_nhdsWithin
      exact h.mono fun v hv ↦ wilsonTailArg_pos hγ hv
  have h := (Real.tendsto_log_nhdsGT_zero.comp hArg).atBot_mul_const_of_neg (show (-2 : ℝ) < 0 by norm_num)
  refine h.congr' ?_
  have hτ : wilsonShortEnd ε ρ < T := by
    dsimp [T, wilsonFullEnd]
    exact lt_add_of_pos_right _ (by positivity)
  have hev : ∀ᶠ v in 𝓝[<] T, v ∈ Ioi (wilsonShortEnd ε ρ) := nhdsWithin_le_nhds (Ioi_mem_nhds hτ)
  filter_upwards [hev] with v hv
  simp only [wilsonHeatTime, if_neg (not_le_of_gt (show wilsonShortEnd ε ρ < v from hv)), a, mul_comm, Function.comp_apply, T]

/-- The actual convolution in the renormalization clock converges in
operator norm at the finite terminal value of that clock. -/
theorem angledConvolutionPath4_wilson_terminal (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (hm : 0 < (m * u).re) (ε ρ γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t ↦ angledConvolutionPath4 L hu huRe m (wilsonHeatTime ε ρ γ t))
      (𝓝[<] (wilsonFullEnd ε ρ γ)) (𝓝 (angledConvolutionResolvent4 L hu huRe m hm)) :=
  (angledConvolutionPath4_tendsto_resolvent L hu huRe m hm).comp (wilsonHeatTime_tendsto_terminal ε ρ γ hγ)

end PAM4D
