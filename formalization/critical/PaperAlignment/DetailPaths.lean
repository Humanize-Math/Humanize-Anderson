import Critical.Paths
import Critical.Secant
import Mathlib.Analysis.SpecificLimits.Normed

/-! Appendix C.7. Exact geometric allowances in the two directions of travel.
All comparisons use the existing dyadic mass step, including the last partial strip. -/
noncomputable section
namespace Critical.Paths
open Dyadic Filter Topology
set_option maxHeartbeats 650000

variable {η c C R : ℝ} {j k : ℕ} {V : ℕ → ℝ}

def geometric (C c : ℝ) (j : ℕ) :=
  C*Real.exp (-c*scale j)/(1-Real.exp (-c*scale j))

private theorem base_lt (hc : 0 < c) (j : ℕ) : Real.exp (-c*scale j) < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (scale_pos j))

theorem poly_series (hη : 0 < η) (j : ℕ) :
    HasSum (fun i : ℕ => scale (j+i)^(-η)) (poly 1 η j) := by
  have hr := Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hη)
  have hh := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (scale j ^ (-η))
  rw [← div_eq_mul_inv,← one_mul (scale j^(-η))] at hh
  unfold poly
  convert hh using 1
  ext i
  rw [one_mul,scale,scale,pow_add,Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (i:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

theorem exp_series (hc : 0 < c) (j : ℕ) :
    Summable (fun i : ℕ => Real.exp (-c*scale (j+i))) ∧
    (∑' i : ℕ, Real.exp (-c*scale (j+i))) ≤ geometric 1 c j := by
  let r := Real.exp (-c*scale j)
  have ht := (hasSum_geometric_of_lt_one (Real.exp_pos _).le (base_lt hc j)).mul_left r
  have he (i : ℕ) : Real.exp (-c*scale (j+i)) ≤ r*r^i := by
    have hp : (i:ℝ)+1 ≤ 2^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ,Nat.cast_succ]
        linarith only [ih,Nat.cast_nonneg (α:=ℝ) i]
    unfold r
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,scale,pow_add]
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ c*2^j by positivity)
    unfold scale
    linarith only [hh]
  have hs := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) he ht.summable
  refine ⟨hs,(hs.tsum_le_tsum he ht.summable).trans_eq ?_⟩
  rw [ht.tsum_eq,geometric,one_mul,div_eq_mul_inv]

private theorem geometric_nonneg (hC : 0 < C) (hc : 0 < c) (j : ℕ) :
    0 ≤ geometric C c j :=
  div_nonneg (mul_pos hC (Real.exp_pos _)).le (sub_pos.mpr (base_lt hc j)).le

theorem geometric_step (hC : 0 < C) (hc : 0 < c) (j : ℕ) :
    C*Real.exp (-c*scale j) ≤ geometric C c j - geometric C c (j+1) := by
  let r := Real.exp (-c*scale j)
  have hr : 0 < r := Real.exp_pos _
  have hh : r < 1 := base_lt hc j
  have hq : r^2 ≤ r := pow_le_of_le_one hr.le hh.le (by decide)
  have hx : Real.exp (-c*scale (j+1)) = r^2 := by
    rw [scale_succ,← mul_assoc,mul_two,Real.exp_add]
    exact (sq r).symm
  unfold geometric
  rw [hx,le_sub_iff_add_le]
  change C*r + C*r^2/(1-r^2) ≤ C*r/(1-r)
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr hh) (sub_le_sub_left hq _))).trans_eq ?_
  have hr' := sub_pos.mpr hh
  field_simp
  ring

theorem MassSteps.suffix (h : MassSteps C η c j k V) (hj : j ≤ k)
    (hC : 0 < C) (hη : 0 < η) (hc : 0 < c) (hr : 0 ≤ R)
    (hv : |V k| ≤ R)
    (hs : poly C η j*(2*R+1)+geometric C c j ≤ R+1) :
    |V j - V k| ≤ poly C η j*(2*R+1)+geometric C c j ∧ |V j| ≤ 2*R+1 := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [sub_self,abs_zero]
    exact ⟨add_nonneg (mul_nonneg (poly_nonneg hC hη _) (by positivity))
      (geometric_nonneg hC hc _),by linarith⟩
  | of_succ j hj ih =>
    have hg := geometric_step hC hc j
    have hp := mul_le_mul_of_nonneg_right (poly_anti hC hη (Nat.le_succ j))
      (show 0 ≤ 2*R+1 by positivity)
    have he := mul_pos hC (Real.exp_pos (-c*scale j))
    have hi := ih (fun i hi => h i (Nat.le_of_succ_le hi)) (by linarith only [hp,hg,he,hs])
    have hu := mul_le_mul_of_nonneg_left hi.2
      (mul_pos hC (Real.rpow_pos_of_pos (scale_pos j) (-η))).le
    have hw := (h j le_rfl hj).trans (add_le_add hu hg)
    rw [← poly_diff C hη] at hw
    have hb : |V j-V k| ≤ poly C η j*(2*R+1)+geometric C c j := by
      linarith only [abs_sub_le (V j) (V (j+1)) (V k),hw,hi.1]
    exact ⟨hb,by linarith only [abs_sub_abs_le_abs_sub (V j) (V k),hb,hs,hv]⟩

theorem MassSteps.ascend (h : MassSteps C η c j k V) (hj : j ≤ k)
    (hC : 0 < C) (hη : 0 < η) (hc : 0 < c)
    (hs : ∀ i, j ≤ i → i < k → C*scale i^(-η) ≤ 1/2) :
    |V k| ≤ Real.exp (2*poly C η j)*(|V j|+2*geometric C c j) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have he := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (poly_nonneg hC hη k))
    have hg := geometric_nonneg hC hc k
    exact (le_add_of_nonneg_right (show 0 ≤ 2*geometric C c k by positivity)).trans
      (le_mul_of_one_le_left (by positivity) he)
  | of_succ j hj ih =>
    let b := C*Real.exp (-c*scale j)
    let u := C*scale j^(-η)
    have hu : 0 ≤ u := (mul_pos hC (Real.rpow_pos_of_pos (scale_pos j) _)).le
    have hl : u ≤ 1/2 := hs j le_rfl hj
    have hb : 0 ≤ b := (mul_pos hC (Real.exp_pos _)).le
    have ht : |V (j+1)| ≤ |V j| + u*|V (j+1)| + b := by
      have hv := abs_sub_abs_le_abs_sub (V (j+1)) (V j)
      rw [abs_sub_comm] at hv
      unfold u b
      linarith only [hv,h j le_rfl hj]
    have h₀ : |V (j+1)| ≤ 2*(|V j| + b) := by
      linarith only [ht,mul_le_mul_of_nonneg_right hl (abs_nonneg (V (j+1)))]
    have ha : |V (j+1)|+2*geometric C c (j+1) ≤
        Real.exp (2*u)*(|V j|+2*geometric C c j) := by
      have hg := geometric_nonneg hC hc (j+1)
      have hk : b ≤ geometric C c j-geometric C c (j+1) := geometric_step hC hc _
      refine le_trans (b:=(2*u+1)*(|V j|+2*geometric C c j)) ?_
        (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (add_nonneg (abs_nonneg _)
          (mul_nonneg (by norm_num) (geometric_nonneg hC hc _))))
      linarith only [ht,hb,hk,mul_le_mul_of_nonneg_left h₀ hu,
        mul_le_mul_of_nonneg_left (show b ≤ geometric C c j by linarith only [hk,hg]) hu,
        mul_nonneg hu hb]
    refine (ih (fun i hi => h i (Nat.le_of_succ_le hi))
      (fun i hi => hs i (Nat.le_of_succ_le hi))).trans ?_
    refine (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add]
    have hu' : poly C η j-poly C η (j+1) = u := poly_diff _ hη j
    rw [show 2*poly C η (j+1)+2*u = 2*poly C η j by linarith only [hu']]

end Critical.Paths

namespace Critical.Secant
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {N A ε y z : ℝ} {G H : E}

theorem Rectangle.back_weight (h : Rectangle N A (2*ε) y z G H) (hn : 0 ≤ N) :
    (1-2*A)*weight N y G ≤ (1+2*A)*weight N z H+16*ε := by
  have ha := abs_add_le z (y-z)
  rw [show z+(y-z)=y by ring,abs_sub_comm y z] at ha
  have hb := norm_add_le H (G-H)
  rw [show H+(G-H)=G by abel,norm_sub_rev G H] at hb
  have hh := h.propagate hn
  unfold weight at *
  linarith only [ha,mul_le_mul_of_nonneg_left hb hn,hh]

theorem Rectangle.back_numeric (h : Rectangle N A (2*ε) y z G H)
    (hn : 0 ≤ N) (he : 0 ≤ ε) (ha : 2*A ≤ 1/4) :
    weight N y G ≤ 2*weight (2*N) z H+22*ε := by
  have h₀ : 0 ≤ weight N z H := by unfold weight; positivity
  have h₁ : 0 ≤ weight N y G := by unfold weight; positivity
  have hm : weight N z H ≤ weight (2*N) z H :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hn]) (norm_nonneg _))
  linarith only [h.back_weight hn,mul_le_mul_of_nonneg_right ha h₀,
    mul_le_mul_of_nonneg_right ha h₁,h₀,he,hm]

end Critical.Secant
