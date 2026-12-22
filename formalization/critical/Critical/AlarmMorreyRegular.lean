import Critical.AlarmMorreyEquation
import FixedMass.RareRayleighMarkedForm

/-! A weak Poisson equation with L² + L¹ right hand side and an L²
Morrey bound implies a power heat defect. Apply the equation first to
the heat extension of a compact test on [a,t], then send the test to
the solution in L², and only then decrease a to zero. -/
noncomputable section
namespace Critical.Shield.Alarm.Morrey
open FixedMass PAM4D MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3000


variable {u F : EuclideanRealL2} {H : Coordinates 4 → ℝ} {a s t A β : ℝ}

private theorem integrate {f g : ℝ → ℝ} {D E : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hβ : 0 < β) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∀ s ∈ Icc a t, HasDerivAt f (-g s) s)
    (hg : ∀ s ∈ Icc a t, g s ≤ D + E*s^(β-1)) :
    f a ≤ f t + D*t + (E/β)*t^β := by
  let b s := f s + D*s + (E/β)*s^β
  have hh (s) (hs : s ∈ Icc a t) : ∃ v, HasDerivAt b v s ∧ 0 ≤ v := by
    refine ⟨_,((hf s hs).add ((hasDerivAt_id' s).const_mul D)).add
      ((Real.hasDerivAt_rpow_const (p := β) (.inl (ha.trans_le hs.1).ne')).const_mul (E/β)),?_⟩
    rw [← mul_assoc (E/β),div_mul_cancel₀ _ hβ.ne']
    linarith only [hg s hs]
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a t)
    (show ContinuousOn b (Icc a t) from fun s hs =>
      (hh s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (hh s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      obtain ⟨v,hv,hv'⟩ := hh s (interior_subset hs)
      rw [hv.deriv]
      exact hv')
  have hp := hm (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat
  refine le_trans ?_ hp
  exact (le_add_of_nonneg_right (mul_nonneg hD ha.le)).trans
    (le_add_of_nonneg_right (by positivity))

private theorem approximate (hH : Integrable H)
    (h : hasWeakNegativeLaplacian4 u (fun x => F x + H x)) (hβ : 0 < β) (h₀ : 0 ≤ A)
    (hA : ∀ {s : ℝ}, 0 < s → ∀ x, ‖rareEuclideanHeatFn s u x‖ ≤ A*s^(β-1))
    (ha : 0 < a) (hat : a ≤ t) :
    ⟪u,rareEuclideanHeatAtTime a u⟫_ℝ ≤ ⟪u,rareEuclideanHeatAtTime t u⟫_ℝ +
      ‖F‖*‖u‖*t + ((∫ x, ‖H x‖)*A/β)*t^β := by
  let K := ∫ x, ‖H x‖
  have hk : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  let f (z : EuclideanRealL2) := ⟪u,rareEuclideanHeatAtTime a z⟫_ℝ
  let g (z : EuclideanRealL2) := ⟪u,rareEuclideanHeatAtTime t z⟫_ℝ +
    (‖F‖*‖z‖ + K*((4*Real.pi*a)⁻¹*‖z-u‖))*t + (K*A/β)*t^β
  have hc : ∀ z, f z ≤ g z := by
    intro z
    refine denseRange_rareWeakPDETest_asLp.induction_on (p := fun y => f y ≤ g y)
      z (isClosed_le (show Continuous f by unfold f; fun_prop)
        (show Continuous g by unfold g; fun_prop)) (fun k => ?_)
    exact integrate (f := fun s => ⟪u,rareEuclideanHeatAtTime s k.asLp⟫_ℝ)
      ha hat hβ (by positivity) (mul_nonneg hk h₀)
      (fun s hs => derivative u k (ha.trans_le hs.1))
      (fun s hs => source_bound hH h hA ha hs.1 k)
  simpa only [f,g,K,sub_self,norm_zero,mul_zero,add_zero] using hc u

private theorem defect (hH : Integrable H)
    (h : hasWeakNegativeLaplacian4 u (fun x => F x + H x)) (hβ : 0 < β) (h₀ : 0 ≤ A)
    (hA : ∀ {s : ℝ}, 0 < s → ∀ x, ‖rareEuclideanHeatFn s u x‖ ≤ A*s^(β-1))
    (ht : 0 < t) :
    ‖u‖^2 ≤ ⟪u,rareEuclideanHeatAtTime t u⟫_ℝ +
      ‖F‖*‖u‖*t + ((∫ x, ‖H x‖)*A/β)*t^β := by
  rw [← real_inner_self_eq_norm_sq]
  have hh : Tendsto (fun s => ⟪u,rareEuclideanHeatAtTime s u⟫_ℝ)
      (𝓝[>] (0:ℝ)) (𝓝 ⟪u,u⟫_ℝ) :=
    tendsto_const_nhds.inner ((tendsto_rareEuclideanHeatAtTime_zero u).mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s h₁ h₂
  exact approximate hH h hβ h₀ hA h₁ (le_of_lt h₂)

theorem regular (hH : Integrable H) (h : hasWeakNegativeLaplacian4 u (fun x => F x + H x))
    {ω M : ℝ} (hω : 0 < ω) (ht : ω ≤ 1) (hm : 0 ≤ M)
    (hc : ∀ (y : Coordinates 4) {r : ℝ}, 0 < r →
      (∫ t in Metric.closedBall y r, (u t)^2) ≤ M*r^(2*ω)) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t u-u‖ ≤ C*t^β := by
  obtain ⟨A,h₀,hA⟩ := power_bound hω ht hm hc
  let β := ω/2
  have hb : 0 < β := half_pos hω
  let K := ∫ x, ‖H x‖
  have hk : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  let D := 2*(‖F‖*‖u‖ + K*A/β)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Real.sqrt D,β/2,Real.sqrt_nonneg _,half_pos hb,fun t ht' hu => ?_⟩
  have hh := defect hH h hb h₀ hA ht'
  have hn : ‖rareEuclideanHeatAtTime t u‖ ≤ ‖u‖ :=
    ((rareEuclideanHeatAtTime t).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le t)
        (norm_nonneg _)).trans_eq (one_mul _))
  have hr : t ≤ t^β := by
    have := Real.rpow_le_rpow_of_exponent_ge ht' hu (show β ≤ 1 by dsimp [β]; linarith)
    rwa [Real.rpow_one] at this
  have hs : (t^(β/2))^2 = t^β := by
    rw [← Real.rpow_mul_natCast ht'.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_rev,norm_sub_sq_real,mul_pow,Real.sq_sqrt hd,hs]
  dsimp only [D,K]
  linarith only [hh,pow_le_pow_left₀ (norm_nonneg _) hn 2,
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ ‖F‖*‖u‖)]

end Critical.Shield.Alarm.Morrey

