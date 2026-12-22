import PaperAlignment.FixedGap
import Critical.TransitArcFixedStage

/-! Local variational problem for the same Hamiltonian at another measurement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

open Backheat
local notation "j₀" => g.grid.firstFace y
local notation "G₀" => matrixHeat (G x₀) (cube x₀ (And.left hx₀))
local notation "τ₀" => Contact.S (h.contact p.bound p.arc)
local notation "R₀" => reaction (Contact.b (h.contact p.bound p.arc)) t₀ (kinetic x₀)


theorem ref_operator (z : ℕ → Ω) :
    Local.op G₀ (h.layer j₀ z) τ₀ = (G₀).screened (c₀).s ((c₀).b.A z) := by
  change Local.op G₀ ((c₀).b.A z) (c₀).S = _
  rw [Local.op,(c₀).corr_eq]
  rfl

theorem ref_stage_gap (z : ℕ → Ω) :
    Screen.Lower G₀ (Screen.form (h.layer j₀ z)) τ₀ (β/2) := by
  intro u
  rw [Alarm.level_eq,Screen.mass,p.ref_operator h hx₀ z]
  exact p.screen_gap h hx₀ z u

def refStage (z : ℕ → Ω) :
    Stage G₀ (h.layer j₀ z) τ₀ (β/2) where
  pos := (c₀).positive
  lower := p.ref_stage_gap h hx₀ z
  symm := (h.stage j₀).symmetric (restore W z)
  R := R₀ z
  eqn := by
    rw [p.ref_operator h hx₀ z]
    exact p.matrix_inverse h hx₀ z

private theorem reference_approx {a : RealAxis.HeatSymbol} {f : UnitTorusL2} {t R δ ε : ℝ} {x : UnitTorus}
    {H : Hamiltonian} (d : Stage a H t δ)
    (hd : 0 < δ) (he : 0 ≤ ε)
    (hr : Local.Ritz a H t ε (testing R x) Set.univ f) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
      ‖d.R f - (u:UnitTorusL2)‖ ≤ t*Real.sqrt (ε/δ) := by
  let v : UnitTorusDomain := ⟨d.R f,d.eqn.inDomain f⟩
  have hv : Local.op a H t v = f := d.eqn.apply_inverse f
  exact hr.approx (v:=v) d.pos hd he d.lower d.symm hv

theorem ref_ritz_close (z : ℕ → Ω) {f : UnitTorusL2} {R ε : ℝ} {x : UnitTorus} (he : 0 ≤ ε)
    (hr : Local.Ritz G₀ (h.layer j₀ z) τ₀ ε (testing R x) Set.univ f) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
      ‖R₀ z f - (u:UnitTorusL2)‖ ≤ τ₀*Real.sqrt (ε/(β/2)) :=
  reference_approx (p.refStage h hx₀ z) (half_pos q.beta) he hr


end Shot
end Gauge
end Critical.Shield.Method.Vary
