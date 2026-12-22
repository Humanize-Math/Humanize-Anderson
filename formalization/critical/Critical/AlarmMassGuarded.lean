import Critical.AlarmMassGuard

/-! The provisional bound comes from the same clock margin
that controls the terminal variance. -/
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

theorem Visit.Retained.Guarded.mono {r : v.Retained} {A H H' : ℝ}
    (h : r.Guarded A H) (hh : H ≤ H') : r.Guarded A H' := by
  intro j hj x hx hp
  have he : r.allowance H x / 3 ≤ r.allowance H' x / 3 := by
    have := v.p.i.length_pos
    unfold allowance
    gcongr
  exact ⟨fun s => ((h j hj x hx hp).third s).trans he,((h j hj x hx hp).mean).trans he,
    ((h j hj x hx hp).edges).trans he⟩

theorem MassData.of_guarded (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Guarded (coefficient (G n)) (e n/length b n)) :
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
  refine MassData.of_smooth step h hl hG A hh ?_
  filter_upwards [hc,hl.eventually h₀,hl.eventually hj,
    hl.eventually (eventually_ge_atTop (1200/β)),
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

end Critical.Shield.Alarm
