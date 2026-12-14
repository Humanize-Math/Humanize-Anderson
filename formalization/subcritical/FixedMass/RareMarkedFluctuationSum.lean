import FixedMass.RareWeakLimitTesting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The tested marked increment bounds in §6 are summable over the
physical blocks between the starting radius and the observation radius. -/

open Filter
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

theorem exists_summable_marked_window_envelope {P Q q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hq : 0 < q) (hq' : q < 1) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧ Summable b ∧
      ∀ (i : ℕ) {x : ℝ}, P*q^i ≤ x → x ≤ Q*q^i →
        x^2*(1+|Real.log x|)^4+x^3 ≤ b i := by
  let A := 1+|Real.log P|+|Real.log Q|+|Real.log q|
  let b (i : ℕ) := (Q^2*A^4)*(((i:ℝ)+1)^4*(q^2)^i)+Q^3*(q^3)^i
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hq₂ : 0 < q^2 := pow_pos hq _
  have hq₂' : q^2 < 1 := pow_lt_one₀ hq.le hq' (by decide)
  have hq₃' : q^3 < 1 := pow_lt_one₀ hq.le hq' (by decide)
  have hSum : Summable (fun i : ℕ => ((i:ℝ)+1)^4*(q^2)^i) := by
    have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 4
      (r := q^2) (by rwa [Real.norm_of_nonneg hq₂.le]))
    convert h.mul_right (q^2)⁻¹ using 1
    funext i
    push_cast
    rw [mul_assoc,show (q^2)^(i+1)*(q^2)⁻¹ = (q^2)^i by
      rw [pow_succ,mul_assoc,mul_inv_cancel₀ hq₂.ne',mul_one]]
  refine ⟨b,fun i => by dsimp only [b]; positivity,?_,?_⟩
  · exact (hSum.mul_left (Q^2*A^4)).add
      ((summable_geometric_of_lt_one (pow_nonneg hq.le _) hq₃').mul_left (Q^3))
  intro i x hLow hHigh
  have hx : 0 < x := (mul_pos hP (pow_pos hq _)).trans_le hLow
  have hLogLow : Real.log P+(i:ℝ)*Real.log q ≤ Real.log x := by
    rw [← Real.log_pow,← Real.log_mul hP.ne' (pow_ne_zero _ hq.ne')]
    exact Real.log_le_log (mul_pos hP (pow_pos hq _)) hLow
  have hLogHigh : Real.log x ≤ Real.log Q+(i:ℝ)*Real.log q := by
    rw [← Real.log_pow,← Real.log_mul hQ.ne' (pow_ne_zero _ hq.ne')]
    exact Real.log_le_log hx hHigh
  have hLog : 1+|Real.log x| ≤ A*((i:ℝ)+1) := by
    have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    have hp := neg_abs_le (Real.log P)
    have hQ' := le_abs_self (Real.log Q)
    have hqL := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log q)) hi
    have hqU := mul_le_mul_of_nonneg_left (le_abs_self (Real.log q)) hi
    have hP' := mul_nonneg (abs_nonneg (Real.log P)) hi
    have hQ'' := mul_nonneg (abs_nonneg (Real.log Q)) hi
    rw [show A*((i:ℝ)+1) = 1+(|Real.log P|+|Real.log Q|+|Real.log q|+
        (i:ℝ)*(1+|Real.log P|+|Real.log Q|+|Real.log q|)) by dsimp only [A]; ring,
      add_le_add_iff_left,abs_le]
    constructor <;> nlinarith only [hLogLow,hLogHigh,hp,hQ',hqL,hqU,hP',hQ'',hi,
      abs_nonneg (Real.log P),abs_nonneg (Real.log Q),abs_nonneg (Real.log q)]
  have h₂ := pow_le_pow_left₀ hx.le hHigh 2
  have h₃ := pow_le_pow_left₀ hx.le hHigh 3
  have h₄ := pow_le_pow_left₀ (show 0 ≤ 1+|Real.log x| by positivity) hLog 4
  calc
    _ ≤ (Q*q^i)^2*(A*((i:ℝ)+1))^4+(Q*q^i)^3 :=
      add_le_add (mul_le_mul h₂ h₄ (by positivity) (by positivity)) h₃
    _ = b i := by dsimp only [b]; rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,
      Nat.mul_comm i 2,Nat.mul_comm i 3,pow_mul,pow_mul]; ring

theorem tendsto_marked_fluctuation_of_summable_windows {X : Type*} [NormedAddCommGroup X]
    (F A : ℕ → ℕ → X) (D : ℕ → ℕ → ℕ → X) (N : ℕ → ℕ → ℕ) (z : ℕ → ℝ)
    (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (hSum : Summable b)
    (hTel : ∀ j, ∀ᶠ n in atTop, F j n = A j n+∑ i ∈ Finset.range (N j n), D j (j+i) n)
    (hStep : ∀ j, ∀ᶠ n in atTop, ∀ i < N j n, ‖D j (j+i) n‖ ≤ b (j+i)+z n)
    (hSmall : ∀ j, Tendsto (fun n => ‖A j n‖+(N j n:ℝ)*z n) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => F p.1 p.2) rareIteratedLimit (𝓝 0) := by
  let tail (j : ℕ) := (∑' i, b i)-(∑ i ∈ Finset.range j, b i)
  have hTail : Tendsto tail atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => ∑' i, b i) atTop (𝓝 (∑' i, b i)) := tendsto_const_nhds
    simpa only [tail,sub_self] using (hConst.sub hSum.hasSum.tendsto_sum_nat)
  have hFinite (j M : ℕ) : (∑ i ∈ Finset.range M, b (j+i)) ≤ tail j := by
    have hBound := hSum.sum_le_tsum (Finset.range (j+M)) (fun i _ => hb i)
    rw [Finset.sum_range_add] at hBound
    dsimp only [tail]
    linarith only [hBound]
  refine rareIteratedLimit_tendsto_iff.mpr fun ε hε => ?_
  filter_upwards [hTail.eventually_lt_const (show 0 < ε/2 by positivity)] with j hj
  filter_upwards [hTel j, hStep j,
    (hSmall j).eventually_lt_const (show 0 < ε/2 by positivity)] with n hFn hDn hAn
  rw [dist_zero_right,hFn]
  have hB := calc
    ‖A j n+∑ i ∈ Finset.range (N j n), D j (j+i) n‖
      ≤ ‖A j n‖+∑ i ∈ Finset.range (N j n), ‖D j (j+i) n‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ ≤ ‖A j n‖+∑ i ∈ Finset.range (N j n), (b (j+i)+z n) :=
      add_le_add_left (Finset.sum_le_sum fun i hi => hDn i (Finset.mem_range.mp hi)) _
    _ = ‖A j n‖+(N j n:ℝ)*z n+∑ i ∈ Finset.range (N j n), b (j+i) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    _ ≤ ‖A j n‖+(N j n:ℝ)*z n+tail j := add_le_add_left (hFinite j (N j n)) _
  exact hB.trans_lt ((add_lt_add hAn hj).trans_eq (by ring))

end FixedMass
