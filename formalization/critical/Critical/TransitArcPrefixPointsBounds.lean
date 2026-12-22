import Critical.TransitArcPrefixPoints
import Critical.TransitArcPrefixBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcPrefixPointsBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {clock₀ : Meter.ClockExtension}

def PointSection (g : Gauge W φ m.half B (scale j)) (γ N R T D₀ K δ D ξ : ℝ) : Prop :=
  ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
    0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
    g.PrefixPoints R T p z (-γ*N) K N δ D ξ

theorem PointSection.sectionTests (ha : PointSection g γ N R T D₀ K δ clock₀.D ξ)
    (hc : Meter.Control clock₀.D C) (hk : 0 ≤ K) (hb : Meter.Budget C clock₀.D K N δ ξ)
    (ht : g.Transverse J R A D₀ T) (hw : Window D₀ T (scale j)) (hT : 0 < T) (hj : T < J)
    (f : MassFrame W φ m B J V γ N U κ) (hl : N ≤ scale j) (hm : scale j ≤ 4*N)
    (hs : 1/Real.sqrt (scale j) ≤ (d.s.β/2)/1024) (hu : γ ≤ 1/4) :
    SectionTests g h R T D₀ K δ clock₀ := by
  intro p z e
  by_cases hp : 0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N)
  · have hm' : scale j ∈ Icc (N/2) (4*N) := ⟨by linarith only [hl,f.positive],hm⟩
    apply (ha p z e hp).extended clock₀ hc f.positive hk hb e hw hl hT hj (f.prefix_shot g hm' hu) hs
    intro x hx k
    exact h.live_prefix clock₀ g f hm' hx hs hu
  exact flat_tests ht e f.positive hp _


def PointBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T K δ D ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ j in atTop,
    (∀ g : Gauge W φ m.half B (scale j), PointSection g γ (scale j) R T D₀ K δ D ξ) ∧
    (∀ g : Gauge W φ m.half B (scale (j+1)), PointSection g γ (scale j) R T D₀ K δ D ξ)

theorem PointBounds.sides (p : PointBounds W φ m B γ R T K δ D ξ)
    (hT : 0 < T) (hj : T < J) (hu : γ ≤ 1/4)
    (hK : 1 ≤ K) (hD : 0 < D) (hξ : 2*ξ+δ < 1/2)
    (hts : ∀ D₀ : ℝ, ∀ᶠ j in atTop, ∀ g : Gauge W φ m.half B (scale (j+1)), g.Transverse J R A D₀ T)
    (hf : ∀ᶠ N in atTop, MassComparison W φ m B J V γ N U κ) :
    ∃ a : Meter.ClockExtension, SectionBounds W φ m B J γ R T K δ a := by
  obtain ⟨clock₀,rfl⟩ := Meter.ClockExtension.exists_for hD
  obtain ⟨C,hC⟩ := Meter.control_exists hD
  have hp := zero_lt_one.trans_le hK
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have ht := hs₀.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/1024 by have := s.beta; positivity))
  refine ⟨clock₀,?_⟩
  intro D₀ hd
  have hw := scale_tendsto.eventually (Trajectory.Body.Link.sufficient D₀ T)
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (hts D₀)
  filter_upwards [eventually_ge_atTop (j₀+1),p D₀ hd,scale_tendsto.eventually hf,hw,(tendsto_add_atTop_nat 1).eventually hw,
    ht,(tendsto_add_atTop_nat 1).eventually ht,scale_tendsto.eventually (Meter.budget C clock₀.D hp hξ)]
    with j h₀' h₁ h₂ w w' h₃ h₄ hb z
  have h₅ := h₀ (j-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₅
  have hl := scale_mono (Nat.le_succ j)
  have he : scale (j+1) ≤ 4*scale j := by
    rw [scale_succ]
    linarith only [scale_pos j]
  exact ⟨fun g => (h₁.1 g).sectionTests hC hp.le hb (h₅ g) w hT hj h₂.frame le_rfl (hl.trans he) h₃ hu,
    fun g => (h₁.2 g).sectionTests hC hp.le hb (h₀ j (by omega) g) w' hT hj h₂.frame hl he h₄ hu⟩

end Batch
end Critical.Shield.Method.Vary
