import Critical.AlarmMassContinue

/-! Reduction to smooth-segment contractions. No cutoff or
painted-jump estimate is needed beyond the original data. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem Visit.Retained.Bulk.mono {r : v.Retained} {A H H' : ℝ}
    (h : r.Bulk A H) (hh : H ≤ H') : r.Bulk A H' := by
  intro j hj x hx
  have he : r.allowance H x / 3 ≤ r.allowance H' x / 3 := by
    have := v.p.i.length_pos
    unfold allowance
    gcongr
  exact ⟨fun s => ((h j hj x hx).third s).trans he,((h j hj x hx).mean).trans he,
    ((h j hj x hx).edges).trans he⟩

theorem Visit.Retained.strength_bound {G : KineticMatrix}
    (h : v.p.Origin W φ L B) (ha : coefficient G ≤ 3*Real.pi^2)
    (hx : v.p.x = v.p.i.y*Real.sqrt G.det/v.p.i.length-1) :
    v.p.i.strength ≤ 2*Real.pi := by
  have hp := v.p.i.coupling_pos
  have hh : 3/4 ≤ coefficient G / v.p.i.strength^2 := by
    rw [strength_clock hx]
    linarith only [(abs_le.mp h.clock).1,q.short]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [ha,(le_div_iff₀ (sq_pos_of_pos hp)).mp hh]

theorem MassData.of_smooth (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Bulk (coefficient (G n)) (e n/length b n)) :
    MassData step := by
  obtain ⟨K₀,h₀⟩ := Visit.Retained.initial_window W φ m L B A
  have hj := Visit.Retained.jump_window W φ m L B
  let K := max K₀ 2
  let r := fun n => Mass.rate K 4 (length b n)
  let H := fun n => max (r n) (e n)
  have hh : Tendsto H atTop (𝓝 0) := by
    simpa only [H,r,max_self,Function.comp_def] using (((Mass.rate_zero K 4).comp hl).max he)
  have h₁ := hh.const_mul (5+q.setup.loss.K)
  rw [mul_zero] at h₁
  have h₂ : Tendsto (fun n => coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hG).const_mul (2*Real.pi^2))
  have hb := q.setup.beta
  refine ⟨G,_,hG,h₁,?_⟩
  filter_upwards [hc,hl.eventually h₀,hl.eventually hj,
    hl.eventually (eventually_ge_atTop (600/β)),
    h₁.eventually (gt_mem_nhds (by positivity : 0 < β/2400)),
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
  refine ⟨hx,d,?_⟩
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

end Critical.Shield.Alarm
