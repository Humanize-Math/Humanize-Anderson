import Critical.ContactVolumeWeight

/-! A small interpolation loss suffices to add the quadratic
distance weight in the mean estimate. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter Topology ShortTest.ShortAt EndpointKernel
open Trajectory.FirstContact.Contact
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

variable {g w U A z : ℝ}


theorem full_majorant (hw : 0 < w) (hu : 0 ≤ U) :
    (∫ p, majorant w U p ∂endpointVolume) ≤ 32*U := by
  have hi : Integrable (majorant w U) endpointVolume :=
    (majorant_cont hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [endpointVolume,integral_prod _ hi]
  exact (integral_mono hi.integral_prod_left (integrable_const _) (majorant_row hw hu)).trans_eq
    (by simp)

theorem weighted_mean (hw : 0 < w) (hg : 0 < g) (hu : 0 ≤ U)
    {V : Edge → ℂ} (hv : Continuous V)
    (hb : ∀ p : Edge, ‖V p‖ ≤ U/w^4 * decay w 16 p.1 p.2 ^ 129)
    (hi : (∫ p, ‖V p‖ ∂endpointVolume) ≤ g^(63/32:ℝ)) :
    meanPrice V (w^2) ≤ g^(125/64:ℝ) + g^(127/64:ℝ)*(32*U) := by
  let f (p : Edge) := meanWeight (w^2) (p.2-p.1) * ‖V p‖
  have hf : Continuous f :=
    ((continuous_meanWeight _).comp (continuous_snd.sub continuous_fst)).mul hv.norm
  have h₀ : Integrable f endpointVolume := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h₁ : Integrable (fun p => g^(-(1/64):ℝ)*‖V p‖) endpointVolume :=
    (hv.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have h₂ : Integrable (fun p => g^(127/64:ℝ)*majorant w U p) endpointVolume :=
    ((majorant_cont hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  refine (integral_mono h₀ (h₁.add h₂)
    (fun p => mean_pointwise hw hg hu p.1 p.2 (norm_nonneg _) (hb p))).trans ?_
  rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (full_majorant hw hu) (by positivity))
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ g^(-(1/64):ℝ))).trans_eq
    (by rw [← Real.rpow_add hg]; norm_num)

theorem weight_margin (U : ℝ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0,
      2*(g^(125/64:ℝ) + g^(127/64:ℝ)*(32*U)) ≤ g^(31/16:ℝ) := by
  have hp {s : ℝ} (hs : 0 < s) : Tendsto (fun g : ℝ => g^s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun g : ℝ => g^s) :=
      continuous_id.rpow_const (fun _ => Or.inr hs.le)
    simpa only [ContinuousWithinAt, Real.zero_rpow hs.ne'] using hc.continuousWithinAt
      (s := Set.Ioi 0) (x := 0)
  have he := ((hp (by norm_num : (0:ℝ) < 1/64)).add
    ((hp (by norm_num : (0:ℝ) < 3/64)).mul_const (32*U))).const_mul (2:ℝ)
  rw [zero_mul,zero_add,mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),self_mem_nhdsWithin] with g h hg
  change 0 < g at hg
  change 2*(g^(1/64:ℝ)+g^(3/64:ℝ)*(32*U)) ≤ 1 at h
  have hh := mul_le_of_le_one_left (by positivity : 0 ≤ g^(31/16:ℝ)) h
  rw [mul_assoc,add_mul,mul_right_comm (g^(3/64:ℝ)),← Real.rpow_add hg,← Real.rpow_add hg,
    show (1/64:ℝ)+31/16 = 125/64 by norm_num,
    show (3/64:ℝ)+31/16 = 127/64 by norm_num] at hh
  exact hh

end Critical.Stay.Source
