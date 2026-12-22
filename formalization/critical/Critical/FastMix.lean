import Critical.FastReading
import Critical.FastFrozen

noncomputable section
namespace Critical.LinearFlow
open Set MeasureTheory Filter Coordinates Topology
open scoped NNReal
set_option maxHeartbeats 320000

variable {N K W δ D r : ℝ} {a : Kinetic} {v z y : Fast} {M : ℝ → Kinetic → Fast}

namespace Meter
variable {C ξ : ℝ} {x y u v : Fast}

/-- x is the measured pair at the fixed matrix, y at the nearby
anchor. u and v are the corresponding physical tangent vectors for
the scaled covariance and the kinetic tensor. -/
structure Change (D N W ξ : ℝ) (a : Kinetic) (x y u v : Fast) : Prop where
  fixed : x ∈ box D
  near : y ∈ box D
  first : ‖x-y‖ ≤ D*N^ξ*‖a‖
  size : ‖v‖ ≤ D*N^ξ*(W/N)
  mixed : ‖u-v‖ ≤ D*N^(2*ξ)*(W/N)*‖a‖

def price (C D : ℝ) := C*(D+D^2)

theorem Change.cost (h : Change D N W ξ a x y u v)
    (hc : Control D C) (hn : 0 < N) :
    ‖N • tangent x u - N • tangent y v‖ ≤ price C D*N^(2*ξ)*W*‖a‖ := by
  have hp := hc.positive
  have hc' := zero_lt_one.trans_le hc.large
  have he : ‖tangent x u-tangent x v‖ ≤ C*(D*N^(2*ξ)*(W/N)*‖a‖) := by
    rw [← map_sub]
    exact ((tangent x).le_of_opNorm_le (hc.bound _ h.fixed) _).trans
      (mul_le_mul_of_nonneg_left h.mixed hc'.le)
  have he' : ‖tangent x v-tangent y v‖ ≤ (C*(D*N^ξ*‖a‖))*(D*N^ξ*(W/N)) := by
    rw [← ContinuousLinearMap.sub_apply]
    exact ((tangent x-tangent y).le_of_opNorm_le ((hc.velocity h.fixed h.near).trans
      (mul_le_mul_of_nonneg_left h.first hc'.le)) _).trans
      (mul_le_mul_of_nonneg_left h.size (by positivity))
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ (tangent x v) _).trans
    (add_le_add he he')) hn.le).trans_eq ?_
  rw [price,two_mul ξ,Real.rpow_add hn]
  field_simp
  ring

def Budget (C D K N δ ξ : ℝ) :=
  price C D * N^(2*ξ) * (2*N^(-(1/2:ℝ))) ≤ K/2 * N^(-δ)

theorem budget (C D : ℝ) (hk : 0 < K) (h : 2*ξ+δ < 1/2) :
    ∀ᶠ N in atTop, Budget C D K N δ ξ := by
  have he : Tendsto (fun n : ℝ => 2*price C D * n^(-(1/2-(2*ξ+δ)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr h)).const_mul (2*price C D)
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hk)),eventually_gt_atTop (0:ℝ)] with N hp hn
  refine le_trans (b := 2*price C D*N^(-(1/2-(2*ξ+δ)))*N^(-δ)) ?_
    (mul_le_mul_of_nonneg_right hp.le (by positivity))
  rw [mul_assoc (2*price C D),← Real.rpow_add hn,
    show -(1/2-(2*ξ+δ))+-δ = 2*ξ+-(1/2) by ring,Real.rpow_add hn]
  exact le_of_eq (by ring)

theorem Change.affordable (h : Change D N W ξ a x y u v)
    (hc : Control D C) (hn : 0 < N) (hw : 0 ≤ W)
    (ha : ‖(0:Kinetic)-a‖ ≤ 2*N^(-(1/2:ℝ))) (hb : Budget C D K N δ ξ) :
    ‖N • tangent x u - N • tangent y v‖ ≤ K/2*N^(-δ)*W := by
  have hd := hc.positive
  have hc' := zero_lt_one.trans_le hc.large
  rw [zero_sub,norm_neg] at ha
  refine (h.cost hc hn).trans ?_
  rw [mul_right_comm _ W]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ha (by unfold price; positivity)).trans hb) hw

end Meter
end Critical.LinearFlow

