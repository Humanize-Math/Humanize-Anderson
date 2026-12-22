import Critical.JointOffLayout
import Critical.JointOffSchedule

/-! A geometric sum of actual arc and insertion prices. This version
works with the tested endpoint differences directly. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000



namespace Suffix
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {C δ J H : ℝ}

private theorem budget {η B U L n : ℝ} (hc : 0 < C) (hb : 0 ≤ B)
    (hu : 1 ≤ U) (hl : 1 ≤ L) (hn : n+1 ≤ U*(1+Real.log L)) :
    C*((n+1)*(H*(1+Real.log L))^4*(1/Real.sqrt L)*(1+Real.log L)^8 +
        (B+48*Real.exp 1*1)*η^2*(1+|Real.log η|)^4) ≤
      C*(U*H^4+B+48*Real.exp 1)*envelope L η 8 := by
  have hh := Real.log_nonneg hl
  have hU := zero_lt_one.trans_le hu
  have hf := mul_le_mul_of_nonneg_right hn
    (by positivity : 0 ≤ (H*(1+Real.log L))^4*(1/Real.sqrt L)*(1+Real.log L)^8)
  have he : (n+1)*(H*(1+Real.log L))^4*(1/Real.sqrt L)*(1+Real.log L)^8 ≤
      U*H^4*((1+Real.log L)^(8+5:ℕ)/Real.sqrt L) := by
    convert hf using 1 <;> ring
  unfold envelope
  rw [mul_assoc C,add_assoc (U*H^4),mul_one,mul_assoc (B+48*Real.exp 1)]
  refine mul_le_mul_of_nonneg_left ((add_le_add he le_rfl).trans ?_) hc.le
  rw [add_mul (U*H^4),mul_add (U*H^4),mul_add (B+48*Real.exp 1)]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

theorem total (hc : 0 < C) (hH : 1 ≤ H) (hd : 0 < δ) (k : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L : ℝ in atTop, ∀ {τ n R b} (_h : Layout τ n R δ b L H),
      ∀ (X : ℕ → Z → ℝ) (Y : Z → ℝ) {η : ℝ}, Real.exp b/R ≤ η → η ≤ 1 →
      (∀ i < n, μ.real {z | price C L (Real.exp (τ (i+1))/R) < |X (i+1) z - X i z|} ≤
        5*Real.exp (-((k+1)*L))) →
      μ.real {z | price C L (Real.exp b/R) < |Y z - X n z|} ≤ 5*Real.exp (-((k+1)*L)) →
      μ.real {z | D*envelope L η 8 < |Y z-X 0 z|} ≤ Real.exp (-(k*L)) := by
  obtain ⟨B,hB,hs⟩ :=
    exists_measure_fin_geometric_nonlinear_increments_with_endpoints_abs_gt_le hd 8
  let U := allowance H δ
  have hH' := zero_lt_one.trans_le hH
  have hu : 1 ≤ U := le_add_of_nonneg_left (by positivity)
  have hU := zero_lt_one.trans_le hu
  refine ⟨C*(U*H^4+B+48*Real.exp 1),by positivity,?_⟩
  filter_upwards [poly_budget (5*U) 1] with L hp
  intro τ n R b h X Y η he hu' hx hy
  have hr := h.pos
  have hl := Real.log_nonneg h.unit
  have ht := (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h.stop) hr.le).trans he
  have h₀ := h.logs (h.limits n le_rfl |>.1.trans h.stop) le_rfl
  have hg (i : Fin n) : 1+|Real.log (Real.exp (τ (i.val+1))/R)| ≤ H*(1+Real.log L) :=
    h.logs (h.limits _ i.isLt).1 (h.limits _ i.isLt).2
  let f (i : ℕ) (z : Z) := X (i+1) z - X i z
  let e (_ : Unit) (z : Z) := Y z-X n z
  have hprice := hs (μ := μ) (fun i : Fin n => f i.val) e (fun _ => Real.exp b/R)
    (fun i => Real.exp (τ (i.val+1))/R) (by positivity) ht hu' zero_lt_one h.unit
    (by positivity : 0 ≤ H*(1+Real.log L)) hc.le
    (by positivity : 0 ≤ 5*Real.exp (-((k+1)*L))) h.reverse
    (fun i => by simpa only [Real.log_one,abs_zero,add_zero] using hg i)
    (fun _ => ⟨by positivity,he,by simpa only [Real.log_one,abs_zero,add_zero] using h₀⟩)
    (fun i => hx _ i.isLt) (fun _ => hy)
  simp only [one_pow,mul_one,Fintype.card_unit,Nat.cast_one,Real.log_one,abs_zero,add_zero,
    Fintype.sum_unique] at hprice
  refine (measureReal_mono ?_).trans (hprice.trans ?_)
  · intro z hz
    have hh : (∑ j : Fin n, f j.val z) + e default z = Y z - X 0 z := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j z) n]
      unfold f e
      rw [Finset.sum_range_sub (fun j => X j z)]
      ring
    have hbud := budget (H := H) (η := η) hc hB hu h.unit h.count
    rw [mul_one] at hbud
    have hz' := lt_of_le_of_lt hbud hz
    rw [← hh] at hz'
    exact hz'
  · have hb := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h.unit)
    have h₁ : (n:ℝ)+1 ≤ U*L :=
      h.count.trans (mul_le_mul_of_nonneg_left (by linarith only [hb]) hU.le)
    rw [pow_one] at hp
    have h₂ : ((n:ℝ)+1)*5 ≤ Real.exp L := by linarith only [hp,h₁]
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

end Suffix

end Critical.Shield.Alarm.OffBall
