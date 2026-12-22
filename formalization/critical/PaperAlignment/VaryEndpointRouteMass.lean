import PaperAlignment.VaryEndpointRouteSteps
import PaperAlignment.VaryCrossTwinFast

/-! Mass propagation at all levels on one physical walk. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {d : LocalPlan (α/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}


variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}
  {t : Batch.Transit} {rates : Contact.Rates} {e : TailRange}


variable {ν' : Law} {c' : ℕ → ℝ} {p : Batch W φ m B r k}
  {F : ∀ i, Option (Launch W i b)}

theorem duo_steps [StandardBorelSpace Ω] [Nonempty Ω]
    (hT : TalentiSharpSobolev4)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    (hν' : Tendsto (fun n => (x n).law φ W (c' n)) atTop (𝓝 ν')) (hpos' : 0 < Critical.score ν')
    (hα : 0 < α)
    (hTwin : p.TwinBase F A t J u)
    (o : DuoData φ W u d s m B b J A r t rates e) :
    ∀ᶠ l in atTop, ∀ {Z Z' : ℕ → ℕ → Record.Box},
      Duo (p.installed F A t J) φ W d m B b l J A (|u|+1) r x c c' Z Z' →
      DuoSteps (p.installed F A t J) x c c' Z Z' := by
  let v := p.installed F A t J
  obtain ⟨_,_,_,hseg,_,_,κ,hκ,ht,hr⟩ := hTwin
  have hD : 0 < 8*r.accumulated := by linarith only [r.positive]
  refine Eventually.of_forall ?_
  intro l Z Z' hDuo
  refine duo_steps_of_fast (v:=v) (κ:=κ) hT hw hν hpos hν' hpos' o rfl (fun _ => rfl)
    rfl hα t.pos hseg (hr _ hD) ?_ ?_ hDuo
  · filter_upwards [ht.fast (v:=v) (d:=d) hκ (|u|+1)] with j hj
    intro f k p h a a' ha ha' hk hl
    exact hj h ha ha' hk hl
  filter_upwards [ht.top (v:=v) (d:=d) hκ (|u|+1)] with j hj
  intro f k p h a a' ha ha' hl
  exact hj h ha ha' hl

end Critical.Shield.Method.Vary.MatrixStart
