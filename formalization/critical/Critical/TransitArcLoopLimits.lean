import Critical.TransitArcLoopPrice
import Critical.TransitArcDuoPrice
import Critical.TangentFlowStencilForce

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 370000
variable {N σ : ℝ}
local notation "H" => Origin.root N

theorem Wide.external (h : Wide N) :
    allowanceScale N * (1/Real.sqrt N) ≤ 1/(H)^49 ∧
    allowanceScale N * (1/Real.sqrt N)^2 ≤ 1/(H)^99 := by
  have hn := h.1
  have hp := zero_lt_one.trans_le hn
  have hh : 0 < H := by linarith only [h.2.1]
  have hw : allowanceScale N ≤ H :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have he : Real.sqrt N = (H)^50 := by
    rw [Real.sqrt_eq_rpow]
    unfold Origin.root
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [he]
  constructor
  · exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 1/(H)^50)).trans_eq
      (by field_simp;ring)
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_eq (by field_simp;ring)

theorem Wide.low_price (h : Wide N) (hs : 0 ≤ σ) :
    512*(2048*(20480*(2048*(allowanceScale N * duoScale N σ)))) ≤ (H)^14*σ := by
  have hn := h.1
  have hh : 1 ≤ H := by linarith only [h.2.1]
  have hv := zero_lt_one.trans_le hh
  have hw : allowanceScale N ≤ H :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hc : 512*2048*20480*2048 ≤ (H)^3 :=
    le_trans (by norm_num : (512:ℝ)*2048*20480*2048 ≤ 4000000000^3)
      (pow_le_pow_left₀ (by norm_num) h.2.1 _)
  rw [duoScale]
  refine le_trans (b:=(512*2048*20480*2048)*(H)*((H)^10*σ)) ?_ ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (by norm_num)) (by positivity))
    ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hv.le)
    (show 0 ≤ (H)^10*σ by positivity)).trans_eq (by ring)

theorem Wide.high_price (h : Wide N) (hs : 0 ≤ σ) :
    512*(2048*pairCost (2048*(allowanceScale N * (1/Real.sqrt N) * duoScale N σ/4000257))) ≤
      σ/(H)^25 := by
  have hn := h.1
  have hh : 1 ≤ H := by linarith only [h.2.1]
  have hv := zero_lt_one.trans_le hh
  have hm := Stay.traceMass_nonneg
  have hu : 128*Stay.traceMass + 1 ≤ H := by linarith only [h.2.2,h.2.1]
  have hp := zero_lt_one.trans_le hn
  have hw : 0 ≤ allowanceScale N := by unfold allowanceScale;positivity
  have hc : 512*2048*20480*2048 ≤ (H)^13 :=
    le_trans (by norm_num : (512:ℝ)*2048*20480*2048 ≤ 4000000000^3)
      ((pow_le_pow_left₀ (by norm_num) h.2.1 _).trans (pow_le_pow_right₀ hh (by decide)))
  let A := allowanceScale N * (1/Real.sqrt N) * duoScale N σ/4000257
  have hA : 0 ≤ A := by unfold A duoScale;positivity
  have hx : A ≤ 1/(H)^49*((H)^10*σ) :=
    (div_le_self (by unfold duoScale;positivity) (by norm_num : (1:ℝ) ≤ 4000257)).trans
      (mul_le_mul_of_nonneg_right h.external.1 (show 0 ≤ (H)^10*σ by positivity))
  refine le_trans (b:=(512*2048*20480*2048)*(128*Stay.traceMass+1)*A)
    (le_of_eq (by unfold pairCost A;ring)) ?_
  exact (mul_le_mul (mul_le_mul hc hu (by positivity) (by positivity))
    hx hA (by positivity)).trans_eq (by field_simp;ring)

end Critical.Tangent.Cubic.Feed
