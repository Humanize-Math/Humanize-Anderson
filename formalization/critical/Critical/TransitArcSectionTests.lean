import Critical.TransitArcGroundedGate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcGroundedMeterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N




variable {x y : State} {i : Cutoff}


variable {D₀ : ℝ} {g : Gauge W φ m.half B (scale j)}

/-- In a section the scalar constraint is imposed at the terminal time of g.
The pair used in the secant estimate is evaluated at the earlier common time. -/
def SectionTests (g : Gauge W φ m.half B (scale j))
    (h : StripRange W φ m B J γ N) (R T D₀ K δ : ℝ) (clock₀ : Meter.ClockExtension) : Prop :=
  ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
    g.ZeroTests R T p z (fun x _ => h.live clock₀ (scale j) x) K N δ

theorem SectionTests.side {clock₀ : Meter.ClockExtension} (hs : SectionTests g h R T D₀ K δ clock₀)
    (ht : g.Transverse J R A D₀ T) (hv : 5*R ≤ 9/2*V)
    (hl : N ≤ scale j) (hu : scale j ≤ 2*N) (hn : 2 ≤ N)
    (hk : 1 ≤ K) (hj : 32*D₀ ≤ scale j)
    (f : MassComparison W φ m B J V γ N U κ)
    (he : N*clock₀.C*modePrice κ N ≤ E) :
    MeasuredSide W φ m B J V (h.live clock₀) j D₀ K N δ E := by
  intro p z ha hx hy
  have ht' : g.SideControl R T p z (fun x _ => h.live clock₀ (scale j) x) K N δ :=
    ⟨ht.2 ha,hs p z ha⟩
  obtain ⟨a,b,ha',hb',hline⟩ := ht'.uniform_line ht.1 ha hn hk hl hu hj
  obtain ⟨c,hc',rfl⟩ := grounded_gate ht.1 hv
    ⟨ha.left,ha.left,ha.first,ha.first⟩ ha'
  obtain ⟨e,he',rfl⟩ := grounded_gate ht.1 hv
    ⟨ha.right,ha.right,ha.last,ha.last⟩ hb'
  have hm : scale j ∈ Icc (N/2) (4*N) :=
    ⟨by linarith only [hn,hl],by linarith only [hn,hu]⟩
  exact ⟨_,_,(f.live_change clock₀ h hm hc' hx.gate rfl).trans he,
    (f.live_change clock₀ h hm he' hy.gate rfl).trans he,hline⟩

def SectionBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J γ R T K δ : ℝ) (clock₀ : Meter.ClockExtension) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ j in atTop, ∀ h : StripRange W φ m B J γ (scale j),
    (∀ g : Gauge W φ m.half B (scale j), SectionTests g h R T D₀ K δ clock₀) ∧
    (∀ g : Gauge W φ m.half B (scale (j+1)), SectionTests g h R T D₀ K δ clock₀)

end Batch
end Critical.Shield.Method.Vary
