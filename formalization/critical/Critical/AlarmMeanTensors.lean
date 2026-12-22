import Critical.AlarmMeanUniform

/-! Integrated variance from projected second and third moments,
with neither scalar mean asymptotics nor jump estimates as inputs. -/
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

theorem MassData.of_tensors (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (b n).p.a.ω = matrixSymbol (G n) ∧
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Tensors (e n)) :
    MassData step := by
  obtain ⟨d,hd,h₀⟩ := Visit.Retained.matched_uniform step h hl hG (hc.mono fun _ hh => hh.2.1)
  let H := fun n => max (max (e n) (d n)) (max (1/length b n) (Mass.rate 2 0 (length b n)))
  have ht : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self,Function.comp_def,one_div] using
      ((he.max hd).max (hl.inv_tendsto_atTop.max ((Mass.rate_zero 2 0).comp hl)))
  have hu := ht.const_mul 12
  rw [mul_zero] at hu
  have hv := hu.const_mul (meanScale q.setup.loss.K (1200/β))
  rw [mul_zero] at hv
  refine MassData.of_random step h hl hG A hv ?_
  filter_upwards [hc,h₀,Visit.Retained.cut_small step h hl,
    hu.eventually (ge_mem_nhds zero_lt_one),Visit.Retained.notch_uniform step h hl]
    with n hn hd' h₁ h₂ h₃
  have hh : e n ≤ H n := (le_max_left _ _).trans (le_max_left _ _)
  have he' : d n ≤ H n := (le_max_right _ _).trans (le_max_left _ _)
  have hp := hd'.1.trans he'
  have ha := hn.2.2.2.mono hh
  have hm : (step n).Matched (coefficient (G n)) (H n) :=
    ⟨hd'.2.1,fun x hx => (hd'.2.2 x hx).trans he'⟩
  have hj : (step n).Notches (H n) :=
    h₃ hp h₂ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) ha
  exact ⟨hn.1,hn.2.1,hn.2.2.1,ha.random (h n) hp h₂ hm hj h₁⟩

end Critical.Shield.Alarm
