import PaperAlignment.FixedActive
import PaperAlignment.FixedThermal
import Critical.TransitSparseCells
import Critical.TransitMomentSite

/-! The terminal charge of a matched trial controls the signed integrals
for every nearby measurement at the active center. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match






variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ




def ReferenceControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {w : Input} {N θ M : ℝ} (d : Board s w N θ M)
    {C J R : ℝ} {n : ℕ},
    ∀ (hr : Regime C N θ) {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ)
    {X : TangentV} (hc : d.charge hk X ≤ 4*(1+C)*Real.exp (-6*A/25))
    (hx : X.1 = 1) (hv : ‖direction (reverseVelocity (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ Tangent.Radii.radius N A θ k) (hhi : Tangent.Radii.radius N A θ k ≤ Real.exp (-A/90))
    (ht : CellsReady s C)
    (hd : d.CellRuns hk X J R n) (hN : 0 < N)
    (hctrl : Covered W φ m B J R N) (hs : ActiveCenter W φ m B J R N n w)
    (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (halarm : s.SiteAlarms J R)
    {Y : ℝ} (_b : s.Large Y N) (p : s.Shot (-N/100)) (h : s.Room w) ,
    let v := reverseVelocity (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
    ‖kinetic v‖ ≤ A^2 →
    (ν₀).real (h.safe (s.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) ∧
    ∀ {x₀ : State} (hx₀ : Shot.Allows β w x₀), (∀ᶠ u in 𝓝 w, Shot.Allows β u x₀) →
      p.AtReference h hx₀ (direction v) (Real.exp (-A/6000))

theorem reference_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ A in atTop, ReferenceControl W φ m B A := by
  filter_upwards [Shot.Sparse.measurement_relay W φ m B,Shot.reference_estimate W φ m hc]
    with A hrelay hprice
  intro s w N θ M d C J R n hr k hk X hD hx hv hlo hhi ht hd hN hctrl hs hn ha ha' Y b p h v hkin
  obtain ⟨he,hstep⟩ := d.measure_at_center hr hk hD hx hv hlo hhi ht hrelay hd hN hctrl hs hn ha ha' p h
  have hp : w ∈ Plate β J A := by rw [ha];exact hs.2.plate hctrl.positive hN
  have h₁ : -w.1 ≤ 2*N := hs.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
    (by fun_prop) continuousAt_const (fun h => h.top.trans h.short)
  exact hprice p h b hp.1 d.fit.low (hp.1.trans h₁) d.room he hv hkin le_rfl hstep

end Board
end Gauge
end Critical.Shield.Method.Vary
