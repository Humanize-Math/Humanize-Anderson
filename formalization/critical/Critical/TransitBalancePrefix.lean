import Critical.TransitBalanceCubic

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalancePrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {ρ J : ℝ}


theorem priced_clockCharge (q : Seed.Plan β) {l g h e u : ℕ → ℝ}
    (hg : Fades l ρ g) (hh : Fades l ρ h) (he : Fades l ρ e) (hu : Fades l ρ u) :
    Fades l ρ (fun n => clockCharge q (g n) (h n) (e n) (u n)) :=
  (hg.scale 32).plus ((((he.scale (1200/β)).plus (hh.scale 2)).plus
    (hu.scale (3600/β^2))).mul_right ((2/(10*q.setup.δ))^2))

theorem priced_prefix (h : SpeedAnchors W φ (L+1) B step ρ) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W φ (L+1) B) (hl : Tendsto (length v) atTop atTop)
    (hrec : ∀ n, WideRecord W φ m L B J (v n).p) (hp : ρ < 1/2)
    (hm : PricedAnchors step ρ) :
    Tendsto (fun n => (length v n)^ρ * previousCost (v n) (step n).k) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hd⟩ := h.dynamics hr ho hl hrec hp
  obtain ⟨H,hH,hh⟩ := priced_random h hr ho hl hrec hp
  obtain ⟨F,hF,hf⟩ := hm
  obtain ⟨_,E,_,hE,_,he⟩ := projected_prices step hl hr hrec hp
  have hc : Tendsto (fun n => coefficient (hr.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hr.near).const_mul (2*Real.pi^2))
  have hu := (priced_clockCharge q hF hH hE hε).scale 4
  obtain ⟨R,hR,ht⟩ := scalar_small
  refine squeeze_zero' (.of_forall fun n => mul_nonneg
    (Real.rpow_nonneg (show 0 ≤ length v n from (v n).p.i.length_pos.le) ρ)
    (Finset.sum_nonneg (fun j hj => cost_nonneg
      ((Finset.mem_range.mp hj).le.trans (step n).prior)))) ?_ hu.weighted
  filter_upwards [hd,hh,hf,he,
    hc.eventually (le_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    hc.eventually (ge_mem_nhds (by nlinarith only [Real.pi_le_four,Real.pi_pos] :
      2*Real.pi^2 < 100)),
    hε.plain.eventually (ge_mem_nhds (div_pos q.beta (by norm_num : (0:ℝ) < 2400))),
    (Visit.Retained.cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hd' hh' hf' he' ha hb hε' ht'
  have hn := (v n).p.i.length_pos
  have hk := Visit.Retained.strength_clock (hr.clock n)
  obtain ⟨d,hcost⟩ := hd'
  have h₀ : 0 ≤ ε n := (mul_nonneg hn.le d.run.nonneg).trans hcost
  have h₁ := hf'.1
  have h₂ := hh'.1
  have h₃ := he'.1
  have hβ := q.beta
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn.le ρ)
  refine integrate_prefix (step n) (ho n) d (by unfold clockCharge; positivity) ?_
  have hmean := hh'.2
  have hedges := he'.2
  intro j hj x hx
  exact prefix_clockCharge (step n) (ho n) d ha hb hk hcost hε' hmean hf'.2 h₃ hedges
    (fun _ hy => ht _ (Mass.pos _) (hy.trans ht')) hj hx

end Critical.Shield.Alarm.OffBall.Source.Mark
