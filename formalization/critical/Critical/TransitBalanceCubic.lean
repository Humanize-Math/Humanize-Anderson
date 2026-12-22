import Critical.TransitBalanceThird

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceCubicInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {ρ J : ℝ}


def PricedSmooth (step : ∀ n, (v n).Retained) (ρ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Fades (length v) ρ e ∧ ∀ᶠ n in atTop,
    let t := (full (v n)).logRadius
    ∀ l < (step n).k, ∀ x ∈ Ioo (t l) (t (l+1)),
      volumeCost (mixedSource (v n) x l x) ≤
        radiusTime x * (e n/length v n + e n*Real.exp (-(x-t 0)))

def PricedAnchors (step : ∀ n, (v n).Retained) (ρ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Fades (length v) ρ e ∧ ∀ᶠ n in atTop, 0 ≤ e n ∧ Mixed (step n) (e n)

theorem PricedAnchors.of_local {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {step : ∀ n, (b n).Retained} (ho : ∀ n, (b n).p.Origin W φ L B)
    {e : ℕ → ℝ} (he : Fades (length b) ρ e) (hc : ∀ᶠ n in atTop, MixedLocal (step n) (e n)) :
    PricedAnchors step ρ := by
  have hv := he.scale 2
  refine ⟨_,hv,?_⟩
  filter_upwards [hc] with n hn
  exact ⟨mul_nonneg zero_le_two hn.positive,hn.mixed (ho n)⟩


theorem priced_cubicBudget (A M : ℝ) {u e h d : ℕ → ℝ}
    (he : Fades u ρ e) (hh : Fades u ρ h) (hd : Fades u ρ d) :
    Fades u ρ (fun n => cubicBudget A M (e n) (h n) (d n)) :=
  (he.plus (hh.scale (8*M))).plus
    ((((hh.scale (64+8*A)).mul_right M).plus (hd.scale A)).scale 4)

theorem PricedThird.smooth (hspeed : ρ < 1/2) (h : SpeedAnchors W φ L B step ρ) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (p : m.Profiles) {z₁ a f : ℝ} (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (hm : PricedThird step ρ) :
    PricedSmooth step ρ := by
  have hs (n : ℕ) : (v n).p.a.ω = matrixSymbol (hr.G n) := by rw [hr.symbol n]; rfl
  obtain ⟨G,ε,_,hε,hd⟩ := h.plain.mass ho hl hr.near hs hr.clock
  obtain ⟨_,H,hH,hh⟩ := h
  obtain ⟨F,hF,hg⟩ := hm
  obtain ⟨K,C,N,hK,_,hj⟩ := Mark.slow (L := L) (B := B) W φ m p hz₁ hu ha hf
  have hc : Tendsto (fun n => coefficient (hr.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hr.near).const_mul (2*Real.pi^2))
  obtain ⟨R,hR,ht⟩ := scalar_small
  let D := fun n => C * billJ (length v n)
  have hD : Fades (length v) ρ D :=
    Fades.scale ⟨billJ_small.comp hl,(bill_cost hspeed).comp hl⟩ C
  refine ⟨_,priced_cubicBudget (1200/β) ((2/(10*q.setup.δ))^2) hF hH hD,?_⟩
  filter_upwards [hd,hh,hg,hp _ hK,hl.eventually_ge_atTop N,hl.eventually_ge_atTop 1,
    hc.eventually (le_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    hc.eventually (ge_mem_nhds (by nlinarith only [Real.pi_le_four,Real.pi_pos] :
      2*Real.pi^2 < 100)),
    hε.eventually (ge_mem_nhds (div_pos q.beta (by norm_num : (0:ℝ) < 2400))),
    (Visit.Retained.cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hd' hh' hf' hp' hN h₁ ha' hb hε' ht'
  have hk := Visit.Retained.strength_clock (hr.clock n)
  have heq : coefficient (G n) = coefficient (hr.G n) := by
    apply (div_left_inj' (sq_pos_of_pos (v n).p.i.coupling_pos).ne').mp
    exact (Visit.Retained.strength_clock hd'.1).trans hk.symm
  obtain ⟨d,hcost⟩ := hd'.2
  rw [← heq] at hk ha' hb
  dsimp only at hf' ⊢
  intro j hj' x hx
  have hx' : x ∈ Icc ((step n).logRadius j) ((step n).logRadius (j+1)) := by
    rw [tick_same _ hj'.le,tick_same _ hj']
    exact Ioo_subset_Icc_self hx
  have hb' := (variance_control (step n) (ho n) d ha' hb hk hcost hε' hj' hx').1
  have hj'' := hj'.le.trans (step n).prior
  have he := hj (ho n) hN (full (v n)) j hj'' x (Ioo_subset_Icc_self hx)
    (hp' j hj'' x (Ioo_subset_Icc_self hx))
  have hl' := hf' j hj' x hx
  have ht₀ := tick_same (step n) (Nat.zero_le _)
  rw [← ht₀] at hl'
  have hy := cubic_cost (step n) (ho n) h₁ (fun _ hy => ht _ (Mass.pos _) (hy.trans ht'))
    hh'.2 hj' hx' hb' he hl'
  dsimp only at hy
  rw [ht₀] at hy
  exact hy

theorem PricedSmooth.anchors (d : PricedSmooth step ρ) (hspeed : ρ < 1/4) (p : m.Profiles) (hmv : MovingProbes m)
    (hl : Tendsto (length v) atTop atTop) (r : Reference v)
    (a : Anchors W φ L B step) (ho : ∀ n, (v n).p.Origin W φ L B) :
    PricedAnchors step ρ := by
  obtain ⟨A,u,hu,ha⟩ := a
  obtain ⟨e,he,hc⟩ := d
  obtain ⟨R,hR,hs⟩ := seed_uniform W φ m p hmv L B A
  have hj := jump_uniform W φ m p hmv L B
  let T := 5+4*(2/(10*q.setup.δ))^2
  have ht : 0 ≤ T := by unfold T; positivity
  let H (n : ℕ) := max (e n) (max (R/fourthRoot (length v n)) (T/length v n))
  have hH : Fades (length v) ρ H := he.join ((Fades.fourth hl hspeed R).join
    (Fades.inv hl (by linarith only [hspeed]) T) hl) hl
  have h₂ : Tendsto (fun n => coefficient (r.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have hh : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((hh.tendsto _).comp r.near).const_mul (2*Real.pi^2))
  refine PricedAnchors.of_local ho hH ?_
  filter_upwards [hc,ha,hl.eventually hs,hl.eventually hj,hl.eventually (eventually_ge_atTop (1:ℝ)),
    hu.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn hv h₃ h₄ hl' hg hf
  obtain ⟨c,hb,hm⟩ := hv.1
  have hp := (v n).p.i.length_pos
  have hi := Visit.Retained.strength_bound hb.origin hf.le (r.clock n)
  have hu' : T/length v n ≤ H n := le_max_of_le_right (le_max_right _ _)
  have hv' : R/fourthRoot (length v n) ≤ H n := le_max_of_le_right (le_max_left _ _)
  have he' : e n ≤ H n := le_max_left _ _
  refine ⟨(div_nonneg ht hp.le).trans hu',?_,?_,?_⟩
  · exact (h₃ (step n) hb.origin hb rfl hi hm hv.2 hg).trans
      (mul_le_mul_of_nonneg_left hv' (Mass.pos _).le)
  · refine (h₄ (step n) hb.origin rfl hv.2 hg).trans ?_
    change T / length v n ^ 3 ≤ H n / length v n
    rw [show T / length v n^3 = T / length v n / length v n / length v n by ring]
    exact div_le_div_of_nonneg_right ((div_le_self (div_nonneg ht hp.le) hl').trans hu') hp.le
  intro l hj x hx
  exact (hn l hj x hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right he' hp.le)
      (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le)) (Mass.pos _).le)

end Critical.Shield.Alarm.OffBall.Source.Mark
