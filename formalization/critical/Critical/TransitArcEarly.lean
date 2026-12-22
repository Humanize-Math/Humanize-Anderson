import Critical.StripCarrierChord
import Critical.TransitArcInitial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcEarlyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}

def DirectMeter (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (e : Method q.setup) (B R T κ : ℝ)
    (j : ℕ) (w : ℕ → Record.Box) : Prop :=
  ∀ (g : Gauge W φ e B (scale j)) (g' : Gauge W φ e.half B (scale (j+1))),
    ∀ a b, g.grounded R T (w j) (Gauge.project (scale j) (g.readings (scale j))) a →
      g'.grounded R T (w (j+1)) (Gauge.project (scale j) (g'.readings (scale j))) b →
      ‖a-b‖ ≤ Real.exp (-(8*κ)*scale j)

theorem DirectMeter.fixed {w : ℕ → Record.Box}
    (h : DirectMeter W φ e B R T κ j w) (hn : 1 ≤ scale j) (hk : 1 ≤ K) :
    FixedMeter W φ e B R T K κ j w := by
  intro g g' a b ha hb
  obtain ⟨p,hp,hc⟩ := Trajectory.StripChain.carrier_of_bound hn hk
    (state (j+1) (w (j+1))) (state j (w j)) (h g g' a b ha hb)
  exact ⟨p,_,rfl,congrArg Prod.snd hp,hc⟩

def EarlyMeter (e : Method q.setup) (J u R T κ : ℝ) : Prop :=
  let v := p.registered f A z J
  ∀ D > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ x n, j ≤ n → n < i.last → v.valid i x n →
      RegularEdge d.s.β D n (v.record i x) →
        DirectMeter W φ e B R T κ n (v.record i x)

/-- Use the same auxiliary observation time on both sides of the strip.
The terminal mean and the driving path still use the original method. -/
def EarlyTests (J u κ : ℝ) : Prop :=
  ∃ (γ : ℝ) (q : Plan γ) (e : Method q.setup) (R T K δ L ξ : ℝ),
    d.s.β ≤ γ ∧ 1 ≤ K ∧ 0 < δ ∧ δ < 1 ∧ 0 < L ∧ 2*ξ+δ < 1/2 ∧
    Ample (K/2) ∧ L ≤ (K/2)/4 ∧ Gauge.FastWindow W φ e B R T ∧
    ZeroCosts W φ e B R T K δ L ξ ∧
    p.TopMeter f A z e J u R T κ ∧ p.EarlyMeter f A z e J u R T (24*κ)

def Compared (K δ κ : ℝ) (j : ℕ) (w y : ℕ → Record.Box) : Prop :=
  Comparison (firstChange j (w j) (y j)) (firstChange (j+1) (w (j+1)) (y (j+1)))
    (secondChange (w j) (y j)) (secondChange (w (j+1)) (y (j+1))) K (scale j) δ κ

def PairedStrips (J u K δ κ : ℝ) : Prop :=
  let v := p.registered f A z J
  ∀ D > (0:ℝ), ∀ᶠ j in atTop, ∃ S ∈ Cutoff.approach u,
    ∀ i ∈ S, ∀ i' ∈ S, ∀ x x' n, j ≤ n → n < i.last → n < i'.last →
      v.valid i x n → v.valid i' x' n →
      let w := v.record i x
      let y := v.record i' x'
      Ends (d.s.β/2) D n (w n) (y n) →
      Ends (d.s.β/2) D (n+1) (w (n+1)) (y (n+1)) →
        Compared K δ κ n w y

end Batch
end Critical.Shield.Method.Vary
