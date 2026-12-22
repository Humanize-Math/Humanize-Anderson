import Critical.TransitArcSwitchPrice
import Critical.TransitArcModeRestore
import Critical.ResetCompare

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

variable {u : Space Ω → UnitTorusL2}


open Trajectory.FirstContact LinearFlow
variable {b : Course (Space Ω) m} {n' t η : ℝ} {y z : Contact (Space Ω) β}
local notation "H" => UnitTorusL2

open Alarm.Mass.Force Method.Vary.Gauge ProbabilityTheory
local notation "e" => torusOperatorMode 1
local notation "α₀" => Meter.refSum (RealAxis.HeatSymbol.time (-t)) 0
variable {D E γ κ : ℝ}

def switchModes (y : Contact (Space Ω) β) (t : ℝ) (k : Grid 4) :=
  modeValue y (e k) (Meter.refSum (RealAxis.HeatSymbol.time (-t)) 0 k)

structure SwitchMoment (P : ProbabilityMeasure Ω) (y : Contact (Space Ω) β)
    (τ t M η C D : ℝ) : Prop where
  fourth : FourthBound (supply P) (switchModes y t 0) D
  column : ∀ k, lowProbe k →
    Chargeable (supply P) (modeResponse y (e k) (Meter.refSum (RealAxis.HeatSymbol.time (-t)) 0 k)) τ C η M

def ModeTransfer (P : ProbabilityMeasure Ω) (m : Method q.setup) (M η C : ℝ) : Prop :=
  ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {a b : Course (Space Ω) m} {n n' i j t N D E} {y z : Contact (Space Ω) β},
    Schedule W a n M → Schedule W b n' M → Same a b → Same b a →
    Face a t i → Face b t j → Solution a i t y → Solution b j t z → Screen.Near y.a β →
    Paid W a n i → Paid W b n' j → t ≤ -(η*M)/2 →
    SwitchMoment P y a.τ t M η C D → SwitchMoment P z b.τ t M η C D →
    Meter.AbsoluteCost N D (2*Real.exp (-(η*M)/60)) E →
    Meter.LowChange (supply P) N (switchModes y t) (switchModes z t) E

theorem mode_transfer (P : ProbabilityMeasure Ω) (m : Method q.setup) (C : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ModeTransfer P m M η C := by
  filter_upwards [mode_gap P q C hη hη'] with M h
  intro W a b n n' i j t N D E y z sa sb he hf hi hj hy hz hn ha hb ht hu hv hc
  have hn' : Screen.Near z.a β := hy.symbol.trans (he.symbol.trans hz.symbol.symm) ▸ hn
  refine Meter.LowChange.of_absolute hc hu.fourth hv.fourth ?_ ?_
  · intro k _
    exact ⟨mode_integrable P y hn q.short _ _,mode_integrable P z hn' q.short _ _⟩
  intro k hk
  exact h sa sb he hf hi.bound hj.bound hy hz hn ha hb (hi.inside.1.trans ht)
    (hj.inside.1.trans ht) (hu.column k hk) (hv.column k hk)

theorem low_of_law {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {μ : Measure Z} {ν : Measure Y} {V W : Grid 4 → Z → ℝ} {F G : Grid 4 → Y → ℝ}
    (h₁ : ∀ k, IdentDistrib (V k) (F k) μ ν)
    (h₂ : ∀ k, IdentDistrib (W k) (G k) μ ν)
    (h : Meter.LowChange ν N F G E) : Meter.LowChange μ N V W E := by
  constructor
  · rw [(h₁ 0).variance_eq,(h₂ 0).variance_eq]
    exact h.variance
  have he : Meter.mean μ V = Meter.mean ν F := funext fun k => (h₁ k).integral_eq
  have he' : Meter.mean μ W = Meter.mean ν G := funext fun k => (h₂ k).integral_eq
  rw [he,he']
  exact h.kinetic

end Critical.Shield.Reset
