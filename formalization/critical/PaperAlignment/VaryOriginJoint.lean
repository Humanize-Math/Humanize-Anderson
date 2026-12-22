import PaperAlignment.VaryOriginSpacing
import PaperAlignment.VaryEndpointRouteMass
import PaperAlignment.VaryEndpointScore
import FixedMass.Talenti

/-! Scale by scale comparison, including the last non-dyadic scale. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance varyOriginJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {φ W u} {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}


variable {d s m} {c' : ℕ → ℝ} {a a' : ℝ}

theorem DuoRoutes.marks (h : DuoRoutes φ W u d s m B x c c')
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u a)))
    (hν' : Tendsto (fun n => (x n).law φ W (c' n)) atTop (𝓝 (Shape.laws φ W u a')))
    (hα : 0 < α) :
    Tendsto (fun n => (c' n-c n)/(x n).i.width) atTop (𝓝 (a'-a)) := by
  obtain ⟨b,J,A,r,k,p,F,t,rates,e,hTwin,o,hr⟩ := h
  have hp := VaryEndpoint.family_positive (Shape.family φ W u)
  have hs := MatrixStart.duo_steps FixedMass.talenti_sharp_sobolev_four hw
    hν (hp a) hν' (hp a') hα hTwin o
  obtain ⟨l,⟨Z,Z',hd,hz,hz'⟩,hl⟩ := (hr.and hs).exists
  exact hTwin.mass_spacing hw hν hν' hα hz hz' (hl hd)

end Critical.Trajectory.Chart
