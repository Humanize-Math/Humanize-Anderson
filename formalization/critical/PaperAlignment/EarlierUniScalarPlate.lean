import PaperAlignment.EarlierUniScalar
import PaperAlignment.AmplitudeWorking
import Critical.PivotShort

/-! Uniform change-of-coordinate costs throughout the physical scalar window. -/

noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open Trajectory Trajectory.Body Lifts Shield.Method.Vary Tangent Tangent.Match Tangent.Origin
open scoped FixedMass NNReal
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {c Q d g r a b M C ε Λ N L : ℝ} {T : Readings MatrixData}
local notation "TV" => Velocity MatrixData

open Tangent.Radii
variable {β θ A H : ℝ}

theorem scalar_first_price (h : Working β H N A c Q d) (hN : 65536 ≤ N) (hH : 0 < H)
    (hf : Fit N A θ) (hq : (d*Real.sqrt Q)^2*N ≤ 64) :
    Real.sqrt Q ≤ 1 ∧ |radius N A θ 0 ^ 2*c| ≤ (1+256*H)*N^(-49/50:ℝ) := by
  obtain ⟨hl,hu,_⟩ := h.range hN
  have hn := zero_lt_one.trans hf.positive
  have ha := hn.trans_le hf.low
  have hQ := h.positive
  have h₀ : Q*N ≤ 256 := by
    rw [mul_pow,Real.sq_sqrt hQ.le] at hq
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 2
    linarith only [hq,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ Q*N by positivity)]
  have he : N*Real.exp (-A)^2 ≤ 1 := by
    rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_neg,Real.exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (2*A),hf.low,ha]
  refine ⟨Real.sqrt_le_one.mpr (le_of_mul_le_mul_right (by linarith only [h₀,hN]) hn),?_⟩
  have hm := (le_div_iff₀ (sq_pos_of_pos (Real.exp_pos _))).mp h.mass
  have h₁ := abs_add_le (c-1) 1
  rw [sub_add_cancel,abs_one] at h₁
  have h₂ : Real.exp (-A)^2*|c| ≤ (1+256*H)/N := by
    rw [le_div_iff₀ hn]
    linarith only [he,mul_le_mul_of_nonneg_right hm hn.le,mul_le_mul_of_nonneg_left h₀ hH.le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ Real.exp (-A)^2*N by positivity)]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hf.pos (Nat.zero_le _)).le hf.first.2 2) (abs_nonneg _)).trans ?_
  rw [mul_pow,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans_eq ?_
  rw [div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_mul_natCast hn.le,
    mul_assoc,← Real.rpow_add hn]
  norm_num

theorem scalar_first_window (hH : 0 < H) (hε : 0 < ε) :
    ∀ᶠ N in atTop, 65536 ≤ N ∧ (N^4)⁻¹ ≤ ε ∧ (1+256*H)*N^(-49/50:ℝ) ≤ ε := by
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 49/50)).const_mul (1+256*H)
  rw [mul_zero] at hh
  have hi := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 4)
  filter_upwards [eventually_ge_atTop (65536:ℝ),hi.eventually (ge_mem_nhds hε),
    hh.eventually (ge_mem_nhds hε)] with N hN h₁ h₂
  have hn : 0 < N := by linarith
  refine ⟨hN,?_,by rw [neg_div]; exact h₂⟩
  have h₃ : N^(-(4:ℝ)) ≤ ε := h₁
  rw [Real.rpow_neg hn.le] at h₃
  rw [← Real.rpow_natCast]
  norm_num
  exact h₃

theorem scalar_first_costs (h : Working β H N A c Q d) (hH : 0 < H)
    (hw : 65536 ≤ N ∧ (N^4)⁻¹ ≤ ε ∧ (1+256*H)*N^(-49/50:ℝ) ≤ ε)
    (hf : Fit N A θ) (hq : (d*Real.sqrt Q)^2*N ≤ 64) :
    0 < d ∧ d ≤ 2 ∧ |d-1| ≤ ε ∧ |radius N A θ 0 ^ 2*c| ≤ ε ∧ Real.sqrt Q ≤ 1 := by
  obtain ⟨hl,hu,_⟩ := h.range hw.1
  obtain ⟨hg,hc⟩ := scalar_first_price h hw.1 hH hf hq
  exact ⟨by linarith only [hl],hu,h.kinetic.trans hw.2.1,hc.trans hw.2.2,hg⟩

theorem scalar_first_slopes {ℓ : ℝ} (hd : 0 < d) (hu : d ≤ 2) (hQ : 0 < Q)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : r^2*|d*a| ≤ 2*C*((d*Real.sqrt Q)*ℓ^2)^2)
    (hb : |d^2*b+Gauge.leading (state c Q d)*((d*Real.sqrt Q)^2)^2| ≤ C*((d*Real.sqrt Q)^2)^2*M) :
    r^2*|a| ≤ 4*C*(Real.sqrt Q*ℓ^2)^2 ∧
    |b+(2*Real.pi^2)⁻¹*Q^2| ≤ 4*C*Q^2*M := by
  constructor
  · rw [abs_mul,abs_of_pos hd] at ha
    apply le_of_mul_le_mul_left _ hd
    linarith only [ha,mul_le_mul_of_nonneg_right hu
      (show 0 ≤ 2*C*d*(Real.sqrt Q*ℓ^2)^2 by positivity)]
  have hu' : d^2 ≤ 4 := by nlinarith only [hu,hd]
  rw [scalar_leading,mul_pow d (Real.sqrt Q),Real.sq_sqrt hQ.le] at hb
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  conv_lhs => lhs;rw [← abs_of_pos (sq_pos_of_pos hd)]
  rw [← abs_mul,show d^2*(b+(2*Real.pi^2)⁻¹*Q^2) =
      d^2*b+(2*Real.pi^2)⁻¹ / d^2*(d^2*Q)^2 by field_simp; ring]
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hu' (show 0 ≤ C*d^2*Q^2*M by positivity)])

end Critical.Amplitude
end