import PaperAlignment.AmplitudeChart
import PaperAlignment.MassInput

/-! Working conditions of lines 4071–4079 in the original coordinates.
Both the fluctuation and the mass are multiplied by d in the model. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance amplitudeRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

variable {d c g q : ℝ}
open Trajectory Trajectory.Body Lifts Shield.Prescribed Shield.Method.Vary
open Trajectory.Chart (entries)


variable {β n L J H : ℝ}

structure Working (β H n L c q d : ℝ) : Prop where
  lower : n ≤ L
  upper : L ≤ n+1
  positive : 0 < q
  drift : |((2*Real.pi^2)⁻¹*L*q)⁻¹-1| ≤ 2*β/1000
  mass : |c-1| ≤ H*q/(Real.exp (-L))^2
  kinetic : |d-1| ≤ (n^4)⁻¹

theorem Working.range (h : Working β H n L c q d) (hn : 65536 ≤ n) :
    1/2 ≤ d ∧ d ≤ 2 ∧ |d-1| ≤ 1/Real.sqrt L := by
  have hn' : 1 ≤ n := by linarith
  have h₁ : 2*n ≤ n^4 := by
    have hh := pow_le_pow_right₀ hn' (show 2 ≤ 4 by decide)
    nlinarith only [hn,hh]
  have h₂ := inv_anti₀ (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ n^4 by linarith only [hn,h₁])
  obtain ⟨hl,hu⟩ := abs_le.mp (h.kinetic.trans h₂)
  refine ⟨by linarith,by linarith,h.kinetic.trans ?_⟩
  rw [← one_div]
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith only [hn,h.lower])) ?_
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith only [hn,h.upper,h₁]⟩

theorem Working.chart (h : Working β H n L c q d) (hn : 65536 ≤ n) :
    Gauge.CouplingMatrix β L (state c q d) := by
  obtain ⟨hd,_,hk⟩ := h.range hn
  have hd' : 0 < d := by linarith only [hd]
  have hq := h.positive
  refine ⟨mul_pos hd' (Real.sqrt_pos.mpr hq),?_,by rwa [centered_norm]⟩
  rw [scalar_clock hd' hq.le,div_eq_mul_inv,← mul_inv]
  rw [show (2*Real.pi^2)⁻¹*q*L = (2*Real.pi^2)⁻¹*L*q by ring]
  exact h.drift

theorem Working.valid (h : Working β H n L c q d) (hn : 65536 ≤ n) (hb : β ≤ 1)
    (hH : 0 < H) (hJ : H+1 ≤ J) (hL : 128*J < n) :
    Trajectory.Body.Safe β (2*J) L (state c q d) := by
  have hx := h.chart hn
  have hl := hn.trans h.lower
  have hp : 0 < L := by linarith only [hl]
  let x := state c q d
  have hu := (hx.unit_mass hb hl hH).strength
  change x.2.1 * Real.sqrt L ∈ Set.Icc Real.pi (2*Real.pi) at hu
  have hl₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
    ((by linarith only [Real.two_le_pi] : (1:ℝ) ≤ Real.pi).trans hu.1) 2
  have hu₀ := pow_le_pow_left₀ (Real.pi_pos.trans_le hu.1).le
    (hu.2.trans (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8)) 2
  rw [mul_pow,Real.sq_sqrt hp.le] at hl₀ hu₀
  let D := x.2.1^2/(Real.exp (-L))^2
  have hD : 1 ≤ D := by
    unfold D
    rw [div_eq_mul_inv,← Real.exp_nat_mul,← Real.exp_neg,Nat.cast_ofNat,mul_neg,neg_neg]
    exact (show 1 ≤ x.2.1^2*L by linarith only [hl₀]).trans
      (mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (2*L),hp]) (sq_nonneg _))
  obtain ⟨hd,hd',_⟩ := h.range hn
  have hd₀ : 0 < d := by linarith only [hd]
  have hm : |x.1-1| < (2*J)*x.2.1^2/(Real.exp (-L))^2 := by
    change |d*c-1| < _
    rw [show d*c-1 = d*(c-1)+(d-1) by ring,mul_div_assoc]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_of_pos hd₀]
    have hc : d*|c-1| ≤ 2*H*D := by
      refine (mul_le_mul_of_nonneg_left h.mass hd₀.le).trans ?_
      unfold D
      change d*(H*q/(Real.exp (-L))^2) ≤ 2*H*((d*Real.sqrt q)^2/(Real.exp (-L))^2)
      rw [mul_pow,Real.sq_sqrt h.positive.le,← mul_div_assoc,← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg (mul_nonneg hd₀.le hH.le) h.positive.le)]
    have hk : |d-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    change _ < 2*J*D
    nlinarith only [hc,hk,hD,hJ]
  have hsmall : (2*J)*x.2.1^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,one_mul]
    linarith only [mul_le_mul_of_nonneg_left hu₀ (by linarith : 0 ≤ 2*J),hL,h.lower]
  have hh := hm.trans_le (div_le_div_of_nonneg_right hsmall (sq_nonneg _))
  rw [one_div,← Real.exp_nat_mul,← Real.exp_neg,Nat.cast_ofNat,mul_neg,neg_neg] at hh
  have h₀ := abs_add_le (x.1-1) 1
  rw [sub_add_cancel,abs_one] at h₀
  have hmass : |x.1| ≤ 2*Real.exp (2*L) := by linarith only [h₀,hh,Real.add_one_le_exp (2*L),hp]
  have hinput : Gauge.MassInput β L x := ⟨hx.1,hmass,hx.2⟩
  exact ⟨hinput.inside hb hl,hm,hx.2.1,hx.2.2⟩

#print axioms Working.valid
end Critical.Amplitude
