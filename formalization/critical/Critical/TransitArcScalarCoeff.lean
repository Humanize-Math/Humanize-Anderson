import Critical.FastThetaNearby
import Critical.TransitArcScalarTrial
import Critical.TransitArcFirstPreamble

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 320000

variable {N H K δ b b₀ v v₀ d e W : ℝ} {a L : Kinetic}
open Tangent.Cubic.Feed.Scalar (Range)

def LeadingBounds (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ a : Kinetic, ‖a‖ ≤ radius →
    leading a ≤ H ∧ 1/leading a ≤ H ∧ ∀ L, ‖L‖ ≤ 1 → |leadingMark a L| ≤ H

theorem leading_bounds : ∀ᶠ H in atTop, LeadingBounds H := by
  let Ω := Metric.closedBall (0 : Kinetic) radius
  have hc : IsCompact Ω := isCompact_closedBall _ _
  have hx (a : Kinetic) : a ∈ Ω ↔ ‖a‖ ≤ radius := by
    unfold Ω
    rw [Metric.mem_closedBall,dist_zero_right]
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f:=leading)
    (fun z hz => (leading_smooth ((hx z).mp hz)).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f:=fun a => 1/leading a)
    (fun z hz => (continuousAt_const.div (leading_smooth ((hx z).mp hz)).continuousAt
      (leading_positive ((hx z).mp hz)).ne').continuousWithinAt)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f:=fderiv ℝ leading)
    (fun z hz => ((Trace.leading_twice ((hx z).mp hz)).fderiv_right
      (m:=1) (by norm_num)).continuousAt.continuousWithinAt)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop A,
    eventually_ge_atTop B,eventually_ge_atTop C] with H hH h₁ h₂ h₃
  refine ⟨hH,?_⟩
  intro a ha
  have hh := (hx a).mpr ha
  refine ⟨(le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans ((hA a hh).trans h₁)),
    (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans ((hB a hh).trans h₂)),?_⟩
  intro L hL
  rw [leadingMark,← Real.norm_eq_abs]
  exact ((fderiv ℝ leading a).le_opNorm L).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hL).trans ((hC a hh).trans h₃))

theorem LeadingBounds.range (h : LeadingBounds H) (ha : ‖a‖ ≤ radius) (hL : ‖L‖ ≤ 1)
    (hn : 0 < N) (hb : 1/H ≤ N*b) :
    Range H N (leading a) (leadingMark a L) b := by
  obtain ⟨_,hi,he⟩ := h.2 a ha
  have hp := zero_lt_one.trans_le h.1
  have h₀ := pos_of_mul_pos_right ((one_div_pos.mpr hp).trans_le hb) hn.le
  refine ⟨h.1,leading_positive ha,hi,he _ hL,h₀,(div_le_iff₀ h₀).mpr ?_⟩
  linarith only [(div_le_iff₀ hp).mp hb]

end Critical.LinearFlow.Meter

namespace Critical.Tangent.Cubic.Feed.Scalar
open Origin LinearFlow
set_option maxHeartbeats 330000
variable {N H K δ b b₀ v v₀ d e W : ℝ}

theorem close_start (hn : 1 ≤ N) (hd : δ < 1/200)
    (h : Range H N d e b) (h₀ : Range H N d e b₀)
    (hk : H ≤ K) (hp : 8*K^6 ≤ Origin.root N)
    (hv : |v| ≤ K/N) (hv₀ : |v₀| ≤ K/N)
    (hb : |b-b₀| ≤ 1/(N*Origin.root N^2))
    (hs : |v-v₀| ≤ 1/(N*Origin.root N^2)) :
    |clock N d e b v - clock N d e b₀ v₀| ≤ N^(-(2*δ)) := by
  have hN := zero_lt_one.trans_le hn
  have ht : 0 < Origin.root N := Real.rpow_pos_of_pos hN _
  have hf : H*N ≤ K/(1/N) := by
    rw [one_div,div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right hk hN.le
  have he : K/N = K*(1/N) := by ring
  have hj := jump_bound (h.large.trans hk) h.positive (h.inverse.trans hk) (h.slope.trans hk)
    (one_div_pos.mpr hN) h₀.regular (h₀.floor.trans hf) (hv₀.trans_eq he)
    h.regular (h.floor.trans hf) (hv.trans_eq he)
  rw [clock,clock,← sub_div,abs_div,abs_of_pos hN]
  refine (div_le_div_of_nonneg_right hj hN.le).trans ?_
  calc
    _ ≤ 4*K^6*(1/(N*Origin.root N^2)+1/(N*Origin.root N^2))/(1/N)^2/N := by gcongr
    _ = 8*K^6/Origin.root N^2 := by field_simp; ring
    _ ≤ Origin.root N/Origin.root N^2 := div_le_div_of_nonneg_right hp (sq_nonneg _)
    _ = N^(-(1/100:ℝ)) := by
      rw [Real.rpow_neg hN.le]
      change _ = (Origin.root N)⁻¹
      field_simp
      ring
    _ ≤ N^(-(2*δ)) := Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])

end Critical.Tangent.Cubic.Feed.Scalar
