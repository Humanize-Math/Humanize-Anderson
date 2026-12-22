import Critical.AnnulusPattern
import Critical.PivotRadii

/-! The integer lattice mesh and powers in the block shooting construction. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
open Cylindrical.Local.Lattice
set_option maxHeartbeats 260000

variable {N A θ C : ℝ} {K : ℕ}

def order (N A θ : ℝ) (i : ℕ) := ⌈Real.exp (-phase N A θ i)⌉₊
def annulus (N θ : ℝ) := ⌊N^(θ/2)/2⌋₊
def window (N C : ℝ) := 16*(C*Real.log N)

theorem inv_order {i : ℕ} (h : i < count N A θ) :
    (order N A θ i:ℝ)⁻¹ = radius N A θ i := by
  rw [radius,if_pos h,order]

theorem annular_powers (ht : 0 < θ) (hc : 0 < C) :
    ∀ᶠ N in atTop, 100 ≤ Real.log N ∧ 1 ≤ θ*Real.log N ∧
      2*N ≤ Real.exp (N/100) ∧ window N C+1/2 ≤ annulus N θ ∧
      N^(θ/2)/3 ≤ (annulus N θ:ℝ) ∧ (2:ℝ)*annulus N θ ≤ N^(θ/2) := by
  have hp := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))
  have hl := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/θ))
  have hr := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/200))
  have hk := (isLittleO_log_rpow_atTop (half_pos ht)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/(64*C) by positivity))
  filter_upwards [hp,hl,hr,hk,eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (half_pos ht)).eventually (eventually_ge_atTop 6)]
    with N hn hu ha hb hN hs
  rw [Real.rpow_one] at ha
  have h₁ : 2*N ≤ Real.exp (N/100) := by
    have hh := (div_le_iff₀ hN).mp ha
    calc
      _ ≤ Real.exp 1 * Real.exp (Real.log N) := by
        rw [Real.exp_log hN]
        exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1:ℝ)]) hN.le
      _ ≤ _ := by
        rw [← Real.exp_add,Real.exp_le_exp]
        linarith only [hn,hh]
  have h₂ := (div_le_div_iff₀ (by positivity : 0 < N^(θ/2)) (by positivity : 0 < 64*C)).mp hb
  have h₃ : N^(θ/2)/2 < (annulus N θ:ℝ)+1 := Nat.lt_floor_add_one _
  have h₄ : (annulus N θ:ℝ) ≤ N^(θ/2)/2 := Nat.floor_le (by positivity)
  have he : 1 ≤ θ*Real.log N := by
    rw [mul_comm]
    exact (div_le_iff₀ ht).mp hu
  refine ⟨hn,he,h₁,?_,?_,?_⟩
  · unfold window
    linarith only [h₂,h₃,hs]
  · linarith only [h₃,hs]
  · linarith only [h₄]

theorem Fit.order_low (h : Fit N A θ) {i : ℕ} (hi : i < count N A θ) :
    Real.exp (A/100) ≤ order N A θ i := by
  apply le_trans _ (Nat.le_ceil _)
  rw [Real.exp_le_exp,phase]
  have hh := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le : (i:ℝ) ≤ count N A θ))
    h.width.le
  linarith only [hh]

theorem Fit.order_high (h : Fit N A θ) (hn : 100 ≤ Real.log N) {i : ℕ}
    (hi : i < count N A θ) : (order N A θ i:ℝ) ≤ Real.exp A := by
  have ha := zero_lt_one.trans (h.positive.trans_le h.low)
  have hs : -phase N A θ i + 1 ≤ A := by
    have hh : phase N A θ i = phase N A θ 0 + (i:ℝ)*step N A θ := by
      unfold phase
      push_cast
      ring
    rw [hh,h.time_zero]
    linarith only [hn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) h.width.le]
  have ht : 1 ≤ Real.exp (-phase N A θ i) := by
    rw [Real.one_le_exp_iff,phase]
    linarith only [ha,mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr hi.le : (i:ℝ) ≤ count N A θ)) h.width.le]
  calc
    _ ≤ Real.exp (-phase N A θ i) + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    _ ≤ Real.exp (-phase N A θ i) * Real.exp 1 := by
      nlinarith only [ht,Real.add_one_le_exp (1:ℝ)]
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hs

end Critical.Tangent.Radii

