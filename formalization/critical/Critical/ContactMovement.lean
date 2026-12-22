import Critical.ContactCoupling
import Critical.ContactNoise
import Critical.AlarmTapeShift

/-! A single coupling translates all of the input fields of the
finite prefix. Only this coupling uses a standard Borel source. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem coupled_tape (z : UnitTorus) :
    let Q := (Seed.product P : Measure (ℕ → Ω))
    let F := m.data W φ i r j ∘ restore W
    ∃ π : Measure ((ℕ → Ω) × (ℕ → Ω)), π.map Prod.fst = Q ∧ π.map Prod.snd = Q ∧
      ∀ᵐ w ∂π, Alarm.move z (F w.1) = F w.2 := by
  intro Q F
  have hm : Measurable F := (m.data_measurable W φ i r j).comp (restore_measurable W)
  have he : Q.map F = (supply P).map (m.data W φ i r j) := m.restore_law W φ i r j
  have hh : MeasurePreserving (Alarm.move z) (Q.map F) (Q.map F) := by
    rw [he]
    exact Alarm.tape_preserving W φ i m r j z
  exact Sampling.couple Q hm hh (measurableSet_eq_fun measurable_fst (hm.comp measurable_snd))

end Critical.Shield.Method
