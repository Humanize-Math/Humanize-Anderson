import Critical.TransitArcSectionWindow
import Critical.TransitArcChoice

/-! The canonical entry estimate is retained for every pair with the
same bare coupling and kinetic matrix. This is measured in the very
same live field that controls the rest of the strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyCrossTwinSectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def TwinEntry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V N κ : ℝ) (F : ℝ → State → Fast) : Prop :=
  ∀ M ∈ Icc (N/2) (4*N), ∀ x y : State,
    Recorded W φ m B J V M x → Recorded W φ m B J V M y → x.2 = y.2 →
    dist (F M x) (F M y) ≤ allowance κ N

def TwinIntervals (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (K δ κ : ℝ) : Prop :=
  ∀ D > (0:ℝ), ∀ᶠ j in atTop, ∃ F, MeasuredInterval W φ m B J V r F j D K δ κ ∧
    TwinEntry W φ m B J V (scale j) κ F

def TwinSection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∃ K δ, 1 ≤ K ∧ 0 < δ ∧ TwinIntervals W φ m B J V r K δ κ

def TwinTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) : Prop :=
  ∃ κ > (0:ℝ), 8000000*(d.s.β/2) < 3*κ ∧
    TwinSection W φ m B J V r κ ∧ Gauge.SurveyTests W φ m B V κ

theorem TwinSection.original (h : TwinSection W φ m B J V r κ) :
    SectionControl W φ m B J V r κ := by
  obtain ⟨K,δ,hK,hδ,hi⟩ := h
  refine ⟨K,δ,hK,hδ,fun D hD => ?_⟩
  filter_upwards [hi D hD] with j ⟨F,hF,_⟩
  exact ⟨F,hF⟩

theorem TwinTests.original (h : TwinTests W φ m B J V r) :
    StripTests W φ m B J V r := by
  obtain ⟨κ,hκ,hm,ht,hs⟩ := h
  exact ⟨κ,hκ,hm,Or.inr ht.original,hs⟩

theorem LiveSides.twin_intervals {clock₀ : Meter.ClockExtension}
    (h : LiveSides W φ m B J V γ K δ κ clock₀)
    (hg : ∀ᶠ N in atTop, StripRange W φ m B J γ N) (hk : 0 < κ)
    (hm : ∀ᶠ N in atTop, MassComparison W φ m B J V γ N U κ)
    (hr : ∀ᶠ N in atTop, VisitRates W φ m B J V γ N r κ) :
    TwinIntervals W φ m B J V r K δ κ := by
  intro D' hd'
  filter_upwards [h D' hd',scale_tendsto.eventually hg,
    scale_tendsto.eventually hm,scale_tendsto.eventually hr,
    scale_tendsto.eventually (local_span (W:=W) (φ:=φ) (B:=B) (J:=J) (V:=V) m r hk),
    scale_tendsto.eventually (local_to_allowance hk),scale_tendsto.eventually (mode_budget hk clock₀.C)]
    with j h₁ h₂ h₄ h₅ h₆ h₇ h₈
  obtain ⟨hl,hu⟩ := h₁ h₂
  refine ⟨h₂.live clock₀,⟨h₆ (h₄.live_local clock₀ h₂ h₅ h₈),hl,hu,?_⟩,?_⟩
  · intro i hi hj x y hx hy
    exact (h₄.live_initial clock₀ h₂ hi hj x y hx hy).trans (h₈.trans h₇)
  intro M hM x y hx hy he
  exact (h₄.live_change clock₀ h₂ hM hx.gate hy.gate he).trans (h₈.trans h₇)

end Batch
end Critical.Shield.Method.Vary
