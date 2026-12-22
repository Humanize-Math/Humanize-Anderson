import Critical.TransitArcSectionControl
import Critical.TransitArcSectionTests
import Critical.TransitArcFullWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcDoubleWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def SectionWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J R T : ℝ) : Prop :=
  ∃ A : ℝ, ∀ D₀ : ℝ, ∀ᶠ j in atTop,
    ∃ g : Gauge W φ m.half B (scale j), g.Transverse J R A D₀ T

theorem section_windows (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m.half B N))
    (h : FullWindow W φ m B R T) :
    ∀ᶠ J in atTop, SectionWindow W φ m B J R T := by
  filter_upwards [h] with J ⟨_,A,_,_,h⟩
  refine ⟨A,fun D₀ => ?_⟩
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (h D₀)
  filter_upwards [scale_tendsto.eventually hg,eventually_ge_atTop (j₀+1)] with j ⟨g⟩ hj
  have hh := (h₀ (j-1) (by omega)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hh
  exact ⟨g,hh g⟩

theorem SectionBounds.sides {clock₀ : Meter.ClockExtension}
    (h : SectionBounds W φ m B J γ R T K δ clock₀)
    (hw : SectionWindow W φ m B J R T) (hv : 5*R ≤ 9/2*V) (hK : 1 ≤ K) (hk : 0 < κ)
    (hm : ∀ᶠ N in atTop, MassComparison W φ m B J V γ N U κ) :
    LiveSides W φ m B J V γ K δ κ clock₀ := by
  intro D₀ hd₀
  obtain ⟨A,hA⟩ := hw
  filter_upwards [h D₀ hd₀,hA D₀,(tendsto_add_atTop_nat 1).eventually (hA D₀),
    scale_tendsto.eventually hm,
    scale_tendsto.eventually (local_to_allowance hk),scale_tendsto.eventually (mode_budget hk clock₀.C),
    scale_tendsto.eventually (eventually_ge_atTop (2:ℝ)),
    scale_tendsto.eventually (eventually_ge_atTop (32*D₀))]
    with j h₁ ⟨g,hg⟩ ⟨g',hg'⟩ h₄ h₇ h₈ hn hj z
  have he : scale (j+1) = 2*scale j := (scale_succ j).trans (mul_comm _ _)
  have hl := scale_mono (Nat.le_succ j)
  exact ⟨((h₁ z).1 g).side hg hv le_rfl (hl.trans he.le) hn hK hj h₄ (h₈.trans h₇),
    ((h₁ z).2 g').side hg' hv hl he.le hn hK (hj.trans hl) h₄ (h₈.trans h₇)⟩

/-- All terminal constraints are at β/2. All measurements are at γ. -/
structure SectionEstimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ R T c κ : ℝ) : Prop where
  moving : ∀ᶠ N in atTop, VisitSigned W φ m B J V γ N c κ
  sides : ∃ K δ, 1 ≤ K ∧ 0 < δ ∧ ∃ a : Meter.ClockExtension,
    SectionBounds W φ m B J γ R T K δ a

theorem SectionEstimates.control {c : ℝ} (h : SectionEstimates W φ m B J V γ R T c κ)
    (hw : SectionWindow W φ m B J R T) (hv : 5*R ≤ 9/2*V) (hk : 0 < κ)
    (hg : ∀ᶠ N in atTop, StripRange W φ m B J γ N)
    (hm : ∀ᶠ N in atTop, MassComparison W φ m B J V γ N U κ)
    (hr : ∀ᶠ N in atTop, VisitSigned W φ m B J V γ N c κ → VisitRates W φ m B J V γ N r κ) :
    SectionControl W φ m B J V r κ := by
  obtain ⟨K,δ,hK,hδ,a,hs⟩ := h.sides
  refine ⟨K,δ,hK,hδ,(hs.sides hw hv hK hk hm).intervals hg hk hm ?_⟩
  filter_upwards [h.moving,hr] with N h₁ h₂
  exact h₂ h₁

end Batch
end Critical.Shield.Method.Vary
