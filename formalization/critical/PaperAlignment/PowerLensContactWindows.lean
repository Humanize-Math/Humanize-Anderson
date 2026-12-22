import PaperAlignment.PowerLensContactBox
import PaperAlignment.EarlierBriefLocalCommon

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1300000

theorem contact_gap {A Z r R : ℝ} (hA : 256 ≤ A) (hZ : 30 ≤ Z)
    (hr : 0 ≤ r) (hu : r ≤ R/(⌊A⌋₊:ℝ)^Z) :
    16*A^2*r ≤ R/A^20 := by
  let n := (⌊A⌋₊:ℝ)
  have hn : 16 ≤ n := by unfold n;linarith only [hA,Nat.lt_floor_add_one A]
  have hn' : 1 ≤ n := by linarith only [hn]
  have ha : 0 < A := by linarith only [hA]
  have hn₀ := zero_lt_one.trans_le hn'
  have hu' : A ≤ 2*n := by unfold n;linarith only [hA,Nat.lt_floor_add_one A]
  have he : 16*A^22 ≤ n^Z := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu' 22) (by norm_num)) ?_
    have hf : n^(30:ℕ) ≤ n^Z := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num;exact hZ)
    refine le_trans ?_ hf
    have hg : (16:ℝ)*2^22 ≤ n^8 := le_trans (by norm_num : (16:ℝ)*2^22 ≤ 16^8)
      (pow_le_pow_left₀ (by norm_num) hn 8)
    rw [mul_pow,←mul_assoc,show (30:ℕ)=8+22 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right hg (pow_nonneg hn₀.le _)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ ((le_div_iff₀ (by positivity : 0 < n^Z)).mp hu)
  exact (by ring : 16*A^2*r*A^20 = r*(16*A^22)).trans_le
    (mul_le_mul_of_nonneg_left he hr)

theorem contact_shift {A b u κ Q : ℝ} {a f v : ℕ} (hA : 1 ≤ A)
    (hu : 0 ≤ u) (hQ : 0 ≤ Q) (hb : b ≤ u * A^a) (ha : a ≤ f) :
    b*κ^2*((A^(v+f))⁻¹*Q) ≤ u*κ^2*((A^v)⁻¹*Q) := by
  have ha₀ := zero_lt_one.trans_le hA
  have hm := hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA ha) hu)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (sq_nonneg κ)) (by positivity : 0 ≤ (A^(v+f))⁻¹*Q)) ?_
  rw [pow_add,mul_inv]
  have hx : A^f * (A^f)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  exact le_of_eq (by
    calc
      _ = (A^f*(A^f)⁻¹)*(u*κ^2*((A^v)⁻¹*Q)) := by ring
      _ = _ := by rw [hx,one_mul])

end Critical.Shield.Method.Vary.Gauge.Board
end

