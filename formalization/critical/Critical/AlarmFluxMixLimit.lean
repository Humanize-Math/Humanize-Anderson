import Critical.AlarmFluxIntegral

/-! No rate on matrix convergence is needed. The coefficient from
the variance clock is fixed by the initial physical strength. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}

  {step : ∀ n, (v n).Retained}

def MixedAnchors (step : ∀ n, (v n).Retained) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ e n ∧ Mixed (step n) (e n)

theorem clockCharge_zero (q : Seed.Plan β) {g h e u : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => clockCharge q (g n) (h n) (e n) (u n)) atTop (𝓝 0) := by
  simpa only [clockCharge,mul_zero,zero_mul,zero_add] using
    (hg.const_mul 32).add ((((he.const_mul (1200/β)).add (hh.const_mul 2)).add
      (hu.const_mul (3600/β^2))).mul_const ((2/(10*q.setup.δ))^2))

theorem prefix_limit (h : Anchors W φ L B step) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hm : MixedAnchors step) :
    Tendsto (fun n => previousCost (v n) (step n).k) atTop (𝓝 0) := by
  have hs (n : ℕ) : (v n).p.a.ω = matrixSymbol (hr.G n) := by rw [hr.symbol n]; rfl
  obtain ⟨G,ε,_,hε,hd⟩ := h.mass ho hl hr.near hs hr.clock
  obtain ⟨H,hH,hh⟩ := anchored_random h hr ho hl
  obtain ⟨F,hF,hf⟩ := hm
  obtain ⟨E,hE,he⟩ := Visit.Retained.edge_uniform step ho hl hr.near (.of_forall hs)
  have hc : Tendsto (fun n => coefficient (hr.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hr.near).const_mul (2*Real.pi^2))
  have hu := (clockCharge_zero q hF hH hE hε).const_mul 4
  rw [mul_zero] at hu
  obtain ⟨R,hR,ht⟩ := scalar_small
  refine squeeze_zero' (.of_forall fun n => Finset.sum_nonneg
    (fun j hj => cost_nonneg ((Finset.mem_range.mp hj).le.trans (step n).prior))) ?_ hu
  filter_upwards [hd,hh,hf,he,
    hc.eventually (le_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    hc.eventually (ge_mem_nhds (by nlinarith only [Real.pi_le_four,Real.pi_pos] :
      2*Real.pi^2 < 100)),
    hε.eventually (ge_mem_nhds (div_pos q.beta (by norm_num : (0:ℝ) < 2400))),
    (Visit.Retained.cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hd' hh' hf' he' ha hb hε' ht'
  have hn := (v n).p.i.length_pos
  have hk := Visit.Retained.strength_clock (hr.clock n)
  have heq : coefficient (G n) = coefficient (hr.G n) := by
    apply (div_left_inj' (sq_pos_of_pos (v n).p.i.coupling_pos).ne').mp
    exact (Visit.Retained.strength_clock hd'.1).trans hk.symm
  obtain ⟨d,hcost⟩ := hd'.2
  have h₀ : 0 ≤ ε n := (mul_nonneg hn.le d.run.nonneg).trans hcost
  have h₁ := hf'.1
  have h₂ := hh'.1
  have h₃ := he'.1
  have hβ := q.beta
  refine integrate_prefix (step n) (ho n) d (by unfold clockCharge; positivity) ?_
  have hmean := hh'.2
  have hedges := he'.2
  rw [← heq] at hmean hedges hk ha hb
  intro j hj x hx
  exact prefix_clockCharge (step n) (ho n) d ha hb hk hcost hε' hmean hf'.2 h₃ hedges
    (fun _ hy => ht _ (Mass.pos _) (hy.trans ht')) hj hx

end Critical.Shield.Alarm.OffBall.Source.Mark

