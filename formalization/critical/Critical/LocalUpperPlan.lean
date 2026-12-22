import Critical.LocalUpperGeo

/-! Constants for the comparison at scale w. They depend on the
geometric ratio, the tests and the available compression estimate.
None depends on the number of layers. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Cascade
variable {β : ℝ} {s : Setup β} {B L F C d T : ℝ}

structure Plan (s : Setup β) (B L F C d T : ℝ) where
  q : ℝ
  θ : ℝ
  c : ℝ
  η : ℝ
  A : ℝ
  hq : 0 < q
  upper : q ≤ 1
  gain : 1 < q * Real.sqrt (1+s.g)
  ht : 0 < θ
  split : 2*θ+q = 1
  hc : 0 < c
  he : 0 < η
  large : 1 ≤ A
  zone : max (max 3 B) T ≤ θ*A
  budget : Budget s 1 c η q A
  next : ∀ X, A ≤ X → L*(C*weight (d*θ) X + F*(η*weight c X)) ≤ weight c X

theorem plan (s : Setup β) (B T : ℝ) (hl : 0 < L) (hf : 0 < F)
    (hC : 0 < C) (hd : 0 < d) : Nonempty (Plan s B L F C d T) := by
  let a := Real.sqrt (1+s.g)
  have ha : 1 < a := by
    unfold a
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [s.ratio]
  have ha' := zero_lt_one.trans ha
  obtain ⟨q,hq',hu⟩ := exists_between ((div_lt_one ha').mpr ha)
  have hq := (one_div_pos.mpr ha').trans hq'
  have hg := (div_lt_iff₀ ha').mp hq'
  let θ := (1-q)/2
  have ht : 0 < θ := half_pos (sub_pos.mpr hu)
  have hdt := mul_pos hd ht
  let c := d*θ/2
  have hc : 0 < c := half_pos hdt
  let η := (1/2)/(L*F)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨A,hA,hb⟩ := budget s zero_lt_one hc he hg
  obtain ⟨P,_,hp⟩ := cutoff (mul_pos hl hC) hc (half_lt_self hdt)
    (by norm_num : (0:ℝ) < 1/2)
  let A' := max (max A P) (max (max 3 B) T/θ)
  have hm : max A P ≤ A' := le_max_left _ _
  have hu' := (le_max_left A P).trans hm
  refine ⟨⟨q,θ,c,η,A',hq,hu.le,hg,ht,by unfold θ; ring,hc,he,hA.trans hu',?_,
    (fun X hX => hb X (hu'.trans hX)),?_⟩⟩
  · rw [mul_comm]
    exact (div_le_iff₀ ht).mp (le_max_right _ _)
  · intro X hX
    have hh := hp X ((le_max_right A P).trans (hm.trans hX))
    have hη : L*F*η = 1/2 := mul_div_cancel₀ _ (mul_pos hl hf).ne'
    rw [mul_add,← mul_assoc,← mul_assoc L F,← mul_assoc (L*F),hη]
    linarith only [hh]

theorem small_weight {k c e : ℝ} (hk : 0 < k) (hc : 0 < c) (he : 0 < e) :
    ∃ U : ℝ, ∀ X, U ≤ X → k*weight c X ≤ e := by
  refine ⟨Real.log (k/e)/c,fun X hX => ?_⟩
  have hh : k/e ≤ Real.exp (c*X) := by
    rw [← Real.log_le_iff_le_exp (div_pos hk he),mul_comm]
    exact (div_le_iff₀ hc).mp hX
  rw [weight,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact ((div_le_iff₀ he).mp hh).trans_eq (mul_comm _ _)

theorem Plan.terminal (p : Plan s B L F C d T) (hf : 0 < F)
    (hC : 0 < C) (hd : 0 < d) {e : ℝ} (he : 0 < e) :
    ∃ U : ℝ, 0 < U ∧ p.A ≤ U ∧ p.A ≤ p.q*U ∧
      C*weight (d*p.θ) U + F*(cost s 1 p.η * weight (p.c*p.q) U) ≤ e := by
  obtain ⟨U,hU⟩ := small_weight hC (mul_pos hd p.ht) (half_pos he)
  obtain ⟨V,hV⟩ := small_weight (mul_pos hf (cost_pos s zero_lt_one p.he))
    (mul_pos p.hc p.hq) (half_pos he)
  let W := max (max U V) (max p.A (p.A/p.q))
  have hl : max U V ≤ W := le_max_left _ _
  have hr : max p.A (p.A/p.q) ≤ W := le_max_right _ _
  have ha := (le_max_left _ _).trans hr
  refine ⟨W,(zero_lt_one.trans_le p.large).trans_le ha,ha,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ p.hq).mp ((le_max_right _ _).trans hr)
  · rw [← mul_assoc F]
    exact (add_le_add (hU W ((le_max_left _ _).trans hl))
      (hV W ((le_max_right _ _).trans hl))).trans_eq (add_halves _)

end Cascade
end Critical.Shield
