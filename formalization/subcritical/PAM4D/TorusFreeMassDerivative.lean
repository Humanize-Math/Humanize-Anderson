import PAM4D.TorusFreeResolvent
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Holomorphic mass derivative of the torus free resolvent

The operator-norm resolvent identity gives the derivative `-Gₘ²`
throughout the right half-plane.
-/

open Filter Set
open scoped Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- The free resolvent on the right half-plane, extended by zero to give a
function on the complex mass plane for the derivative statement. -/
def torusFreeMassResolvent (m : ℂ) : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  if h : 0 < m.re then torusFreeResolvent m h else 0

theorem torusFreeMassResolvent_continuousAt {m : ℂ} (hm : 0 < m.re) :
    ContinuousAt (torusFreeMassResolvent (L := L)) m := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let C := (m.re / 2)⁻¹ * m.re⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hN : ∀ᶠ n in 𝓝 m, m.re / 2 < n.re :=
    Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hm))
  have hClose : ∀ᶠ n in 𝓝 m, ‖n - m‖ < ε / (C + 1) := by
    have h := Metric.ball_mem_nhds m (show 0 < ε / (C + 1) by positivity)
    simpa only [Metric.mem_ball, dist_eq_norm] using h
  filter_upwards [hN,hClose] with n hn hdist
  have hn₀ : 0 < n.re := (half_pos hm).trans hn
  rw [dist_eq_norm, torusFreeMassResolvent, dif_pos hn₀, torusFreeMassResolvent, dif_pos hm]
  have hBound : ‖torusFreeResolvent (L := L) n hn₀ - torusFreeResolvent m hm‖ ≤ ‖n - m‖ * C := by
    refine (torusFreeResolvent_sub_norm_le n m hn₀ hm).trans ?_
    dsimp [C]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hm) hn.le) (norm_nonneg _))
      (inv_nonneg.mpr hm.le)
  refine hBound.trans_lt ?_
  have h := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hdist
  nlinarith only [h, norm_nonneg (n - m)]

theorem torusFreeMassResolvent_hasDerivAt {m : ℂ} (hm : 0 < m.re) :
    HasDerivAt (torusFreeMassResolvent (L := L)) (-(torusFreeResolvent m hm * torusFreeResolvent m hm)) m := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  let G := torusFreeResolvent (L := L) m hm
  have hNear : ∀ᶠ n in 𝓝[≠] m, 0 < n.re := nhdsWithin_le_nhds
    (Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hm))
  have hLim : Tendsto (fun n ↦ -(torusFreeMassResolvent (L := L) n * G)) (𝓝[≠] m) (𝓝 (-(G * G))) := by
    have h := torusFreeMassResolvent_continuousAt (L := L) hm
    rw [ContinuousAt, show torusFreeMassResolvent (L := L) m = G by rw [torusFreeMassResolvent, dif_pos hm]] at h
    exact ((h.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).neg
  refine hLim.congr' ?_
  filter_upwards [hNear, self_mem_nhdsWithin] with n hn hnm
  have hne : n ≠ m := hnm
  rw [slope_def_module, torusFreeMassResolvent, dif_pos hn, torusFreeMassResolvent, dif_pos hm,
    torusFreeResolvent_sub, smul_smul]
  have hSign : (n - m)⁻¹ * (m - n) = -1 := by
    rw [show m - n = -(n - m) by ring, mul_neg, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  rw [hSign, neg_one_smul]

end PAM4D
