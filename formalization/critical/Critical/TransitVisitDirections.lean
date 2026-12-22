import Critical.TransitArcVisitAllowed
import Critical.TransitTestedLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitDirectionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000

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


variable {a₀ : State} {c : ℝ}



/-- Require exactly the extra inequalities used at interior observation times. -/
def visitDirections (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ κ J V : ℝ) : Trajectory.DirectionTest where
  allowed M := HarmonicAllowed W φ m B J V γ M κ
  convex M := harmonicAllowed_convex W φ m B J V γ M κ

theorem visit_quiet (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m B A))
    (hg' : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hv : 0 ≤ V) (hb : 2*d.s.β ≤ 1) :
    ∀ᶠ M in atTop, QuietAt (visitDirections W φ m B γ κ J V) W φ m B J V M := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hg.and hg')
  filter_upwards [eventually_ge_atTop T] with M hM n _ w _ hno v
  by_cases h : M < (n:ℝ)+1
  · have hs : ¬NearSite W φ m B J V M n w := fun hu => hno ⟨h,hu⟩
    filter_upwards [not_frequently.mp hs] with u hu N L a b hx hi
    have H := (le_max_left _ _).trans_lt (hx.open_range hi).1
    obtain ⟨⟨g⟩,⟨g'⟩⟩ := ht _ (hM.trans H.le)
    exact (hu ⟨L,hx.site hi hv hb g g'⟩).elim
  refine Filter.Eventually.of_forall ?_
  intro u N L a b hx hi
  exact (h (((le_max_left _ _).trans_lt (hx.open_range hi).1).trans (hx.open_range hi).2.1)).elim

theorem visit_rates_of_limit (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hv : 0 ≤ V) (hb : 4*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (hk : 0 < κ)
    (hk' : 400000*κ ≤ γ) (a : Rules) (hdom : ∀ M n, Trajectory.stateBox n ⊆ a.domain M n) :
    ∀ᶠ N in atTop, VisitRates W φ m B J V γ N
      ((visitDirections W φ m B γ κ J V).limitRule a) κ := by
  apply visit_rates_of_allowed m hg hc hclip hv hb hu hk hk'
  refine .of_forall ?_
  intro M n u hw v _ hv
  exact ((Trajectory.DirectionTest.good _ a).mp (hv u (hdom M n hw))).2

end Batch
end Critical.Shield.Method.Vary
