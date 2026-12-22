import Critical.ClockTimeActual

/-! The kinetic coordinates use the same physical Fourier means
as the determinant in the scalar clock. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeMatrixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical



def observedMean (s : Gauge W φ m B L) (x : State) (j : ℕ) (u : ℝ) (k : Grid 4) :=
  ∫ z, obs k (courseField (s.sample x) j u z) ∂supply P

def observedMatrix (s : Gauge W φ m B L) (x : State) (j : ℕ) (u : ℝ) :=
  Trajectory.Body.G x + TwoLoop.Physical.matrix (s.observedMean x j u)

theorem observed_identity (s : Gauge W φ m B L) (x : State) (j : ℕ) (u : ℝ) :
    s.observedClock x j u =
      Real.sqrt (s.observedMatrix x j u).det /
        (d₀*ProbabilityTheory.variance (Alarm.Kernel.constant (courseField (s.sample x) j u))
          (supply P)) := rfl

theorem matrix_response {j : ℕ} {u V : ℝ}
    (h : ∀ i l, |TwoLoop.Physical.diff (s.observedMean x j u) i l| ≤ V/2) (i l : Fin 4) :
    |s.observedMatrix x j u i l - Trajectory.Body.G x i l| ≤ V := by
  have h₀ := h i l
  have h₁ := h i i
  have h₂ := h l l
  have hp := (abs_nonneg _).trans h₁
  rw [observedMatrix,Matrix.add_apply,add_sub_cancel_left]
  simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · linarith only [h₁,hp]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,hp]

end Gauge
end Critical.Shield.Method.Vary
