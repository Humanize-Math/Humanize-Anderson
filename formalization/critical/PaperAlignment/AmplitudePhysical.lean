import PaperAlignment.AmplitudeBank
import PaperAlignment.AmplitudeCoupling
import PaperAlignment.AmplitudeComplete

/-! The actual symmetric mollifier and probe list imply every column test
for the physical gauges, simultaneously over scalar states. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudePhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}

def SymmetricStrip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M E : ℝ) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    let A := max N (n:ℝ)
    Nonempty (Gauge W φ m B A) ∧ ∀ s : Gauge W φ m B A,
      ∃ b₀ : Gauge.Board s w N θ M, ∀ (L c Q d : ℝ) (a₀ : State),
        w = (-L,Amplitude.state c Q d,a₀) → 0 < d → d ≤ 2 → 0 < Q →
        ∃ (u : ℝ) (v : State), b₀.FourDirection C E L c Q d a₀ u v

variable {E : ℝ}

theorem AmplitudeStrip.physical (h : AmplitudeStrip W φ m B J R N C θ M E)
    (hφ : Amplitude.SymmetricKernel φ) (hm : Amplitude.SymmetricProbes m)
    (hd : Amplitude.SymmetricKernel m.d.φ) : SymmetricStrip W φ m B J R N C θ M E := by
  intro n hn w hw hc
  obtain ⟨hg,hu⟩ := h n hn w hw hc
  refine ⟨hg,?_⟩
  intro s
  obtain ⟨b₀,hb⟩ := hu s
  refine ⟨b₀,?_⟩
  intro L c Q d a₀ he h₁ h₂ h₃
  letI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact hb L c Q d a₀ he h₁ h₂ h₃
    (b₀.verified_columns hφ hm hd (d:=d) (by rw [he]; exact Amplitude.state_matrix c Q d))

end Critical.Shield.Method.Vary

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable (G : ℝ → ℝ → DirectionTest)

def PhysicalStrips {β : ℝ} {q : Seed.Plan β} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ C ≥ (24:ℝ), ∃ θ > 0, θ ≤ 1/5000 ∧ ∃ M > 0,
    ∀ E : ℝ, ∀ᶠ N in atTop, SymmetricStrip W φ m B J R N C θ M E

variable {φ W d s m G}

theorem ScalarStrips.physical (h : ScalarStrips φ W m B)
    (hφ : Amplitude.SymmetricKernel φ) (hm : Amplitude.SymmetricProbes m)
    (hd : Amplitude.SymmetricKernel m.d.φ) : PhysicalStrips φ W m B := by
  refine h.mono fun _ hR => hR.mono ?_
  rintro J ⟨C,hC,θ,hθ,hθ',M,hM,h⟩
  exact ⟨C,hC,θ,hθ,hθ',M,hM,fun E => (h E).mono fun _ h => h.physical hφ hm hd⟩

end Critical.Trajectory.Chart
