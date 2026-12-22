import Critical.TransitArcRegistered

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcModesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def InitialSweep (J u κ : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ D > (0:ℝ), ∀ᶠ i in Cutoff.approach u,
    ∀ t : Launch W i b, f i = some t →
      ∀ a ∈ Critical.Shooting.points (b.ends i), |t.F a| ≤ b.B →
      ∀ x ∈ Critical.Shooting.points (b.ends i), |t.F x| ≤ b.B →
      let w := v.record i a i.last
      let y := v.record i x i.last
      Ends (d.s.β/2) D i.last w y → FastClose κ i.last w y

def ZeroCosts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {β : ℝ} {q : Plan β} (m : Method q.setup)
    (B R T K δ L ξ : ℝ) : Prop :=
  ∀ D > (0:ℝ), ∀ᶠ j in atTop,
    ∃ (g : Gauge W φ m B (scale j)) (g' : Gauge W φ m.half B (scale (j+1))),
      (∀ w y, Ends (β/2) D j w y → g.ModeCosts R T w y K (scale j) δ L ξ) ∧
      (∀ w y, Ends (β/2) D (j+1) w y → g'.ModeCosts R T w y K (scale j) δ L ξ)

def FixedMeter (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {β : ℝ} {q : Plan β} (m : Method q.setup)
    (B R T K κ : ℝ) (j : ℕ) (w : ℕ → Record.Box) : Prop :=
  ∀ (g : Gauge W φ m B (scale j)) (g' : Gauge W φ m.half B (scale (j+1))),
    Carried g g' R T (w j) (w (j+1))
      (Gauge.project (scale j) (g.readings (scale j))) (Gauge.project (scale j) (g'.readings (scale j))) K κ

def RegularEdge (β D : ℝ) (j : ℕ) (w : ℕ → Record.Box) : Prop :=
  Ends (β/2) D j (w j) (w j) ∧ Ends (β/2) D (j+1) (w (j+1)) (w (j+1))

def AlongMeter (J u R T K κ : ℝ) : Prop :=
  let v := p.registered f A z J
  ∀ D > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ x n, j ≤ n → n < i.last → v.valid i x n →
      RegularEdge d.s.β D n (v.record i x) →
        FixedMeter W φ m B R T K κ n (v.record i x)

def ArcModes (J u κ : ℝ) : Prop :=
  ∃ᶠ R : ℝ in atTop, ∃ᶠ T : ℝ in atTop,
    ∃ K δ L ξ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ < 1 ∧ 0 < L ∧ 2*ξ+δ < 1/2 ∧
      Ample (K/2) ∧ L ≤ (K/2)/4 ∧
      ZeroCosts W φ m B R T K δ L ξ ∧ p.AlongMeter f A z J u R T K (24*κ)

theorem FixedMeter.weaken {β : ℝ} {q : Plan β} {m : Method q.setup} {w : ℕ → Record.Box} {ρ : ℝ}
    (h : FixedMeter W φ m B R T K κ j w) (hK : 1 ≤ K) (hr : ρ ≤ κ) :
    FixedMeter W φ m B R T K ρ j w := by
  have he : Real.exp (-(8*κ)*scale j) ≤ Real.exp (-(8*ρ)*scale j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hr]) (scale_pos j).le)
  intro g g' a a' ha ha'
  obtain ⟨p,x,hx,hx',F,Z,hc⟩ := h g g' a a' ha ha'
  refine ⟨p,x,hx,hx',F,Z,hc.size,hc.high,hc.low,?_,fun i hi => (hc.toll i hi).trans he⟩
  intro i hi t ht
  obtain ⟨hl,hu⟩ := hc.along i hi t ht
  exact ⟨hl,fun r h => hu _ ((mul_le_mul_of_nonneg_left he (zero_le_one.trans hK)).trans_lt h)⟩

theorem ZeroCosts.combine {β : ℝ} {q : Plan β} {m : Method q.setup} (h : ZeroCosts W φ m B R T K δ L ξ) (hD : 0 < D) :
    ∀ᶠ j in atTop, ∀ {w y : ℕ → Record.Box},
      Ends (β/2) D j (w j) (y j) →
      Ends (β/2) D (j+1) (w (j+1)) (y (j+1)) →
      (RegularEdge β D j w → FixedMeter W φ m B R T K κ j w) →
      (RegularEdge β D j y → FixedMeter W φ m B R T K κ j y) →
        FourModes W φ m B R T w y j K δ κ L ξ := by
  filter_upwards [h D hD] with j ⟨g,g',hl,hu⟩ w y h₁ h₂ hw hy
  exact ⟨g,g',hl _ _ h₁,hu _ _ h₂,
    hw ⟨⟨h₁.left,h₁.left,h₁.first,h₁.first⟩,⟨h₂.left,h₂.left,h₂.first,h₂.first⟩⟩ g g',
    hy ⟨⟨h₁.right,h₁.right,h₁.last,h₁.last⟩,⟨h₂.right,h₂.right,h₂.last,h₂.last⟩⟩ g g'⟩

end Batch
end Critical.Shield.Method.Vary
