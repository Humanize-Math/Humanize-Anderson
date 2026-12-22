import Critical.ClockThermalPivot
import Critical.PivotContinuation

/-! Local admissibility follows from continuation on two terminal
meshes and the damped tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}



local notation "ProbesAt" => ℕ → Input → State → Prop

def Pivot.LocalControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ)
    (r : Rules) (Y : ProbesAt) : Prop :=
  ∀ {n : ℕ} {A : ℝ} {w : Input} {s : Gauge W φ m B A} (z : Pivot C N) (ρ : State),
    z.hit ρ → ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
    (∀ᶠ u in 𝓝 w, s.Room u) →
    (∀ (p : s.Shot (-N/100)) (h : s.Room w),
      ∃ U i u, p.thermalMotion h U ∧ p.Points h (direction (z.move ρ)) U (u*(z.series ρ).D i) ∧
        z.Read A (-N/100) i u) →
    (NearSite W φ m.half B J R N n w → ∀ g : Gauge W φ m.half B A,
      (∀ᶠ u in 𝓝 w, g.Room u) → z.ViewProbe ρ w g R) →
    (∀ᶠ u in 𝓝[stateBox n] w, Y n u (z.move ρ)) →
      ∀ᶠ u in 𝓝[stateBox n] w, z.move ρ ∈
        (r.tests N n).good u

theorem Pivot.control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C : ℝ)
    (hB : 0 < B) (hb : β ≤ 1/100000000)
    (hclip : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hclip' : OffBall.Clipping W φ (Gauge.crudePrice m.half + 2) (B/2))
    (hC : 0 ≤ C) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M)) (hj : 0 < J)
    (r : Rules) (hK : 184*(1+C)*64 ≤ r.K) (hc' : r.c ≤ 1/100) :
    ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N → Gauge.Core W φ m B J R N →
      Gauge.Covered W φ m.half B J R N → ∀ {Y : ProbesAt},
      (∀ {n : ℕ} {u : Input} {a : State}, a ∈ Gauge.Allowed W φ m B J R N r.c n u →
        Y n u a → a ∈ (r.tests N n).good u) →
      Pivot.LocalControl W φ m B J R N C (observe W φ m.half B J R r) Y := by
  have hr : r.c ≤ 1/16 := by linarith only [hc']
  filter_upwards [Pivot.thermal W φ m J R C hb hclip,Gauge.allowed_near W φ m J R hB hb hclip,
    Pivot.view_near W φ m.half J R (by linarith only [hb]) hclip' hC hg hj] with N h₁ h₂ h₃
  intro hh hh' hg' Y hy n A w s z ρ he ha hn hA hw hp hv ht
  have hm := h₁ hh z ρ he ha hn hA hw hc' hp
  have hu := h₂ hh hh' ha hn hA hw hc' hm
  have hr' := h₃ hg' (r:=r) hr hK z ρ he (w:=w) ha.1 (by rwa [← hA])
  filter_upwards [hu,ht,hr'] with u hu ht hr'
  exact views_good.mpr ⟨hy hu ht,hr'⟩

end Critical.Shield.Method.Vary
