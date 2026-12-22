import Critical.AlarmIncrementMark
import Critical.JointOffKernels

/-! Conditional replacement for a marked kernel. The source cell
weight is the fourth power of the relative radius. This allows a
bounded deterministic noise scale at a sufficiently early cut. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

variable {Z I : Type} [MeasurableSpace Z] {μ : Measure Z} [Fintype I]
    {q L C S : ℝ} {M k : ℕ}

def amount (L S : ℝ) (p : ℕ) := Increment.small L 8 + S*Real.sqrt p

def Scale (L q S : ℝ) : Prop :=
  0 < S ∧ S*q^2*Real.sqrt L ≤ Increment.small L 8 + q^2

theorem ordinary (hl : 1 ≤ L) (q : ℝ) : Scale L q (1/Real.sqrt L) := by
  have hh := Real.sqrt_pos.mpr (zero_lt_one.trans_le hl)
  refine ⟨one_div_pos.mpr hh,?_⟩
  rw [mul_right_comm,one_div_mul_cancel hh.ne',one_mul]
  exact le_add_of_nonneg_left (Increment.small_nonneg hl _)

theorem bound (hl : 1 ≤ L) (hs : 0 ≤ S) (p : ℕ) : 0 ≤ amount L S p :=
  add_nonneg (Increment.small_nonneg hl _) (mul_nonneg hs (Real.sqrt_nonneg _))

private theorem norm_bound {Y : Z → ℝ} (hk : 0 < k)
    (hI : Integrable (fun z => |Y z|^k) μ) {b : ℝ} (hb : 0 ≤ b)
    (h : (∫ z, |Y z|^k ∂μ) ≤ b^k) : eLpNorm Y k μ ≤ ENNReal.ofReal b := by
  have hr : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [eLpNorm_eq_lintegral_rpow_enorm (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k),
    ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast,← ofReal_norm_eq_enorm,Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ => pow_nonneg (abs_nonneg _) _)]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h)
    (by positivity : 0 ≤ 1/(k:ℝ))).trans_eq ?_
  rw [ENNReal.ofReal_pow hb,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne',ENNReal.rpow_one]

theorem assemble (hq : 0 < q) (hu : q ≤ 1) (hc : 1 ≤ C) (hL : 1 ≤ L)
    (hs : Scale L q S) (c : I → Fin M) (hcount : (M : ℝ) ≤ C*(1+|Real.log q|)^4)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (hw' : ∀ i, |w i| ≤ 1)
    (ha : q^4*(∑ i, |w i|) ≤ C) (F G : I → Z → ℝ)
    (hi : ∀ a, iIndepFun (fun i : {i // c i = a} => G i.1) μ)
    (hg : ∀ i, Measurable (G i)) (he : ∀ i, (∫ z, G i z ∂μ) = ∫ z, F i z ∂μ)
    (hl : ∀ᵐ z ∂μ, ∀ i, |F i z - G i z| ≤ 2*(q^5/2))
    (hm : ∀ i (p : ℕ), Integrable (fun z => |G i z|^p) μ ∧
       (∫ z, |G i z|^p ∂μ) ≤ (C*amount L S p)^p)
    (X : Z → ℝ) (hx : ∀ z, X z = ∑ i, q^2*w i*(F i z - ∫ v, F i v ∂μ)) :
    Nonempty (Increment.Marked μ (fun z => q^2*X z) L q C 8) := by
  let W i := q^4*w i
  have hp : 0 < C := zero_lt_one.trans_le hc
  have hW (i) : 0 < W i := mul_pos (pow_pos hq _) (hw i)
  have hsize : ∑ i, |W i| ≤ C := by
    simp only [W,abs_mul,abs_of_pos (pow_pos hq 4),← Finset.mul_sum]
    exact ha
  refine ⟨⟨I,Fin M,c,by rw [Fintype.card_fin]; exact hcount,G,hg,hi,C*S,mul_pos hp hs.1,
    ?_,?_,W,hW,hsize,?_,?_⟩⟩
  · rw [mul_assoc C,mul_assoc C]
    exact mul_le_mul_of_nonneg_left hs.2 hp.le
  · intro i k hk
    have hh := norm_bound hk (hm i k).1 (mul_nonneg hp.le (bound hL hs.1.le k)) (hm i k).2
    simpa only [amount,mul_add,mul_assoc] using hh
  · calc
      _ ≤ ∑ i, q^4*|W i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs,sq]
        exact mul_le_mul_of_nonneg_right (by
          rw [show W i = q^4*w i from rfl,abs_mul,abs_of_pos (pow_pos hq 4)]
          exact mul_le_of_le_one_right (by positivity) (hw' _)) (abs_nonneg _)
      _ ≤ q^4*C := by rw [← Finset.mul_sum]; gcongr
      _ ≤ _ := by
        rw [mul_pow,← pow_mul,sq C,mul_comm (C*C)]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le hc) (by positivity)
  · filter_upwards [hl] with z hz
    rw [hx,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, |W i| * q^3 := by
        apply Finset.sum_le_sum
        intro i _
        rw [he i,← mul_assoc,show q^2*(q^2*w i) = W i by unfold W; ring,
          ← mul_sub,sub_sub_sub_cancel_right,abs_mul]
        exact mul_le_mul_of_nonneg_left ((hz i).trans (by
          rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
          exact pow_le_pow_of_le_one hq.le hu (by decide))) (abs_nonneg _)
      _ ≤ C*q^3 := by rw [← Finset.sum_mul]; gcongr

end Critical.Shield.Alarm.OffBall.Source.Mark

