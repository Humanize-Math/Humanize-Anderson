import FixedMass.PhysicalRareGeometricStart
import FixedMass.RareMarkedGeometricFluctuationExclusions

/-! The completed stages before a fixed marked observation have
logarithmic length and geometrically decreasing radii in reverse. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem physicalMarked_relativeRadius_reverse_stage {a r₀ R : ℝ} (ha : 0 < a)
    {i cut : ℕ} (hi : i ≤ cut) :
    r₀*Real.exp (((cut-i:ℕ):ℝ)*Real.log a)/R =
      (r₀*Real.exp ((cut:ℝ)*Real.log a)/R)*(a⁻¹)^i := by
  rw [Nat.cast_sub hi,sub_mul,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log ha,
    inv_pow]
  ring

set_option maxHeartbeats 2100000 in
theorem physicalMarked_reversed_stage_budget
    {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (L r₀ T : ℕ → ℝ) (hL₀ : ∀ n, 0 < L n) (hr₀ : ∀ n, 0 < r₀ n) (hL : Tendsto L atTop atTop)
    (η : ℕ → ℝ) (hη : ∀ j, b*(a⁻¹)^j ≤ η j ∧ η j ≤ (a⁻¹)^j)
    (head : ℕ → ℕ) (cut : ℕ → ℕ → ℕ) :
    let c (i : ℕ) := (i:ℝ)*Real.log a
    let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
    let R n := r₀ n*Real.exp (T n)
    let e j n := r₀ n*Real.exp (c (cut j n))/R n
    let N j n := cut j n-head n
    let u j i n := r₀ n*Real.exp (c (cut j n-i))/R n
    Tendsto (fun n => r₀ n/R n) atTop (𝓝 0) →
    (∀ n, c (head n) ≤ start n ∧ start n < c (head n+1)) →
    (∀ j, 1 ≤ j → ∀ n, c (cut j n) ≤ T n) →
    (∀ j, 1 ≤ j → Tendsto (e j) atTop (𝓝 (η j))) →
    ∃ Ccount ≥ 0, ∀ j, 1 ≤ j → ∀ᶠ n in atTop,
      head n ≤ cut j n ∧ start n < c (cut j n) ∧
      (N j n:ℝ) ≤ Ccount*(1+Real.log (L n)) ∧
      ∀ i < N j n, (b/2)*(a⁻¹)^(j+i) ≤ u j i n ∧ u j i n ≤ 2*(a⁻¹)^(j+i) := by
  intro c start R e N u hMicro hBracket hStop hLim
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have haLog := Real.log_pos ha
  have hInv : 0 < a⁻¹ := inv_pos.mpr ha₀
  have hMono : Monotone c := fun _ _ hab => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) haLog.le
  refine ⟨1+20/Real.log a,by positivity,?_⟩
  intro j hj
  have hη₀ : 0 < η j := (mul_pos hb (pow_pos hInv j)).trans_le (hη j).1
  have hOrder := eventually_physicalRare_start_lt_of_relative_limit L r₀ T (fun n => c (cut j n))
    hL₀ hr₀ hL hMicro hη₀ (hLim j hj)
  have hLo : b/2*(a⁻¹)^j < η j :=
    (mul_lt_mul_of_pos_right (by linarith only [hb] : b/2 < b) (pow_pos hInv j)).trans_le (hη j).1
  have hHi : η j < 2*(a⁻¹)^j := (hη j).2.trans_lt (by linarith only [pow_pos hInv j])
  filter_upwards [hOrder,hL.eventually_ge_atTop (1:ℝ),(hLim j hj).eventually_const_lt hLo,
    (hLim j hj).eventually_lt_const hHi] with n hn hLn hlo hhi
  have hOrd : head n ≤ cut j n := by
    by_contra! h
    exact (not_lt_of_ge ((hMono h.le).trans (hBracket n).1)) hn
  refine ⟨hOrd,hn,?_,?_⟩
  · have hLg : 0 ≤ Real.log (L n) := Real.log_nonneg hLn
    have hDelta : ((N j n : ℕ):ℝ)*Real.log a ≤ Real.log a+20*Real.log (L n) := by
      dsimp only [N]
      rw [Nat.cast_sub hOrd,sub_mul]
      have hEnd := hStop j hj n
      have hStart := (hBracket n).2
      have hMax := le_max_right (0:ℝ) (T n-20*Real.log (L n))
      dsimp only [c,start] at hEnd hStart
      push_cast at hStart
      linarith only [hEnd,hStart,hMax]
    calc
      _ ≤ (Real.log a+20*Real.log (L n))/Real.log a := (le_div_iff₀ haLog).mpr hDelta
      _ ≤ _ := by
        apply (div_le_iff₀ haLog).mpr
        have hR : 0 ≤ Real.log (L n)*Real.log a := mul_nonneg hLg haLog.le
        have hEq : (1+20/Real.log a)*(1+Real.log (L n))*Real.log a =
            Real.log a+20*Real.log (L n)+(20+Real.log (L n)*Real.log a) := by
          field_simp [haLog.ne'] <;> ring
        rw [hEq]
        linarith only [hR]
  · intro i hi
    have hi' : i ≤ cut j n := (Nat.le_of_lt hi).trans (Nat.sub_le _ _)
    have hEq : u j i n = e j n*(a⁻¹)^i :=
      physicalMarked_relativeRadius_reverse_stage ha₀ hi'
    simp only [hEq,pow_add,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right hlo.le (pow_nonneg hInv.le _),
      mul_le_mul_of_nonneg_right hhi.le (pow_nonneg hInv.le _)⟩

end FixedMass
