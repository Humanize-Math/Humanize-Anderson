import PaperAlignment.VaryCrossTwinFast
import PaperAlignment.VaryOriginDuo

/-! The two arrays from the same controlled experiment may be compared
without any identity-matrix hypothesis at the starting cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body
open Trajectory (Rules Chart)
open Trajectory.Chart Trajectory.Body.Link LinearFlow Gauge
namespace MatrixStart
open Batch
variable {B J : ℝ} {v : Chart} {d : LocalPlan (v.rate/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R T D κ γ : ℝ} {k j : ℕ} {r : Rules} {p : Walk W m B f b k}
  {F : ℝ → State → Fast} {x : ℕ → VaryEndpoint.Frame} {c c' : ℕ → ℝ}

theorem Duo.fast (ht : TwinSection W φ m B J b.B r κ) (hk : 0 < κ)
    (A H : ℝ) (x : ℕ → VaryEndpoint.Frame) (c c' : ℕ → ℝ) :
    ∀ᶠ l in atTop, ∀ {Z Z' : ℕ → ℕ → Record.Box},
      Duo v φ W d m B b l J A H r x c c' Z Z' →
      ∀ᶠ n in atTop, ∀ j, l ≤ j → j < (x n).i.last → FastClose κ j (Z n j) (Z' n j) := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (ht.fast (v:=v) (d:=d) hk H)
  filter_upwards [eventually_ge_atTop j₀] with l hl
  intro Z Z' hd
  filter_upwards [hd] with n ⟨p,hp,hx,hy,hZ,hZ'⟩ j hj hj'
  rw [hZ,hZ']
  exact h₀ j (hl.trans hj) hp hx hy hj hj'

end MatrixStart
end Critical.Shield.Method.Vary
