import Critical.TransitBalanceRandom

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set Seed Method Readout Mass
open scoped FixedMass Topology
local instance transitBalanceDynamicsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

open ProbabilityTheory

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


variable {ρ J : ℝ}

private theorem rates_smooth (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Fades (length b) ρ e) (hspeed : ρ < 1/2)
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Bulk (coefficient (G n)) (e n/length b n)) :
    ∃ E : ℕ → ℝ, Fades (length b) ρ E ∧ ∀ᶠ n in atTop,
      ∃ d : (step n).Dynamics (coefficient (G n)), length b n*d.run.total ≤ E n := by
  obtain ⟨K₀,h₀⟩ := Visit.Retained.initial_window W φ m L B A
  have hj := Visit.Retained.jump_window W φ m L B
  let K := max K₀ 2
  let r := fun n => Mass.rate K 4 (length b n)
  let H := fun n => max (r n) (e n)
  have hh : Fades (length b) ρ H := (Fades.massRate hl hspeed K 4).join he hl
  have h₁ := hh.scale (5+q.setup.loss.K)
  have h₂ : Tendsto (fun n => coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hG).const_mul (2*Real.pi^2))
  have hb := q.setup.beta
  refine ⟨_,h₁,?_⟩
  filter_upwards [hc,hl.eventually h₀,hl.eventually hj,
    hl.eventually (eventually_ge_atTop (600/β)),
    h₁.plain.eventually (gt_mem_nhds (by positivity : 0 < β/2400)),
    h₂.eventually (lt_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn hi hj' hu hH ha ha'
  obtain ⟨hx,⟨c,hc',hc₀⟩,hs⟩ := hn
  have hp : 0 < length b n := (b n).p.i.length_pos
  have h₃ : r n/length b n ≤ H n/length b n :=
    div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  have h₄ : e n/length b n ≤ H n/length b n :=
    div_le_div_of_nonneg_right (le_max_right _ _) hp.le
  have h₅ := Visit.Retained.strength_bound (h n) (le_of_lt ha') hx
  have h₆ : coefficient (G n) ≤ 100 :=
    (le_of_lt ha').trans (by nlinarith only [Real.pi_le_four,Real.pi_pos])
  let d := (step n).dynamics (coefficient (G n)) (h n)
  refine ⟨d,?_⟩
  have ht : d.run.Costs (H n/length b n) (length b n) := by
    refine (step n).continuation (h n) (le_of_lt ha) h₆ hx hu (le_of_lt hH)
      ?_ ?_ (hs.mono h₄)
    · obtain ⟨d₀,ρ,hρ,hh'⟩ := hi (step n) (h n) hc' rfl h₅ hc₀
        (le_max_left K₀ 2) (le_refl 4)
      exact ⟨d₀,ρ,hρ,hh'.trans (mul_le_mul_of_nonneg_left h₃ hρ.le)⟩
    · intro j hz hq
      obtain ⟨d₀,ρ,hρ,hh'⟩ := hj' (step n) (h n) rfl (le_max_right K₀ 2) 4 j hz hq
      exact ⟨d₀,ρ,hρ,hh'.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h₃ hp.le) hρ.le)⟩
  refine (mul_le_mul_of_nonneg_left (d.cost (h n) ht) hp.le).trans_eq ?_
  change length b n * ((5+q.setup.loss.K)*(H n/length b n)) =
    (5+q.setup.loss.K)*H n
  rw [mul_left_comm,mul_div_cancel₀ _ hp.ne']

private theorem rates_guarded (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Fades (length b) ρ e) (hspeed : ρ < 1/2)
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Guarded (coefficient (G n)) (e n/length b n)) :
    ∃ E : ℕ → ℝ, Fades (length b) ρ E ∧ ∀ᶠ n in atTop,
      ∃ d : (step n).Dynamics (coefficient (G n)), length b n*d.run.total ≤ E n := by
  obtain ⟨K₀,h₀⟩ := Visit.Retained.initial_window W φ m L B A
  have hj := Visit.Retained.jump_window W φ m L B
  let K := max K₀ 2
  let r := fun n => Mass.rate K 4 (length b n)
  let H := fun n => max (r n) (e n)
  have hh : Fades (length b) ρ H := (Fades.massRate hl hspeed K 4).join he hl
  have h₁ := hh.scale (5+q.setup.loss.K)
  have h₂ : Tendsto (fun n => coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hG).const_mul (2*Real.pi^2))
  have hb := q.setup.beta
  refine rates_smooth step h hl hG A hh hspeed ?_
  filter_upwards [hc,hl.eventually h₀,hl.eventually hj,
    hl.eventually (eventually_ge_atTop (1200/β)),
    h₁.plain.eventually (gt_mem_nhds (by positivity : 0 < β/2400)),
    h₂.eventually (lt_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn hi hj' hu hH ha ha'
  obtain ⟨hx,⟨c,hc',hc₀⟩,hs⟩ := hn
  have hp : 0 < length b n := (b n).p.i.length_pos
  have h₃ : r n/length b n ≤ H n/length b n :=
    div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  have h₄ : e n/length b n ≤ H n/length b n :=
    div_le_div_of_nonneg_right (le_max_right _ _) hp.le
  have h₅ := Visit.Retained.strength_bound (h n) (le_of_lt ha') hx
  have h₆ : coefficient (G n) ≤ 100 :=
    (le_of_lt ha').trans (by nlinarith only [Real.pi_le_four,Real.pi_pos])
  refine ⟨hx,⟨c,hc',hc₀⟩,?_⟩
  refine (step n).provisional (h n) (le_of_lt ha) h₆ hx hu (le_of_lt hH)
    ?_ ?_ (hs.mono h₄)
  · obtain ⟨d₀,ρ,hρ,hh'⟩ := hi (step n) (h n) hc' rfl h₅ hc₀
      (le_max_left K₀ 2) (le_refl 4)
    exact ⟨d₀,ρ,hρ,hh'.trans (mul_le_mul_of_nonneg_left h₃ hρ.le)⟩
  · intro j hz hq
    obtain ⟨d₀,ρ,hρ,hh'⟩ := hj' (step n) (h n) rfl (le_max_right K₀ 2) 4 j hz hq
    exact ⟨d₀,ρ,hρ,hh'.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h₃ hp.le) hρ.le)⟩

theorem SpeedAnchors.dynamics {step : ∀ n, (b n).Retained}
    (h : SpeedAnchors W φ (L+1) B step ρ) (hr : Reference b)
    (ho : ∀ n, (b n).p.Origin W φ (L+1) B) (hl : Tendsto (length b) atTop atTop)
    (hrec : ∀ n, WideRecord W φ m L B J (b n).p) (hp : ρ < 1/2) :
    ∃ E : ℕ → ℝ, Fades (length b) ρ E ∧ ∀ᶠ n in atTop,
      ∃ d : (step n).Dynamics (coefficient (hr.G n)), length b n*d.run.total ≤ E n := by
  obtain ⟨_,hg,hu⟩ := OffBall.Source.Mark.priced_guarded h hr ho hl hrec hp
  obtain ⟨A,_,_,ha⟩ := h
  refine rates_guarded step ho hl hr.near A hg hp ?_
  filter_upwards [ha,hu] with n hn hm
  exact ⟨hr.clock n,hn.1,hm⟩

end Critical.Shield.Alarm
