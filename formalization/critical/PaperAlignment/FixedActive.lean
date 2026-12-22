import PaperAlignment.FixedThrough
import Critical.TransitSparseCells
import Critical.TransitMomentSite

/-! A charge estimate at a common block implies the motion estimate
at each admissible measurement height. -/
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



theorem measure_at_center (hr : Regime C N θ) {k : ℕ} (hk : k ≤ endIndex)
    {X : TangentV} (hc : d.charge hk X ≤ 4*(1+C)*Real.exp (-6*A/25))
    (hx : X.1 = 1) (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    (ht : CellsReady s C) (hrelay : Shot.Sparse.MeasurementRelay W φ m B A)
    (hd : d.CellRuns hk X J R n) (hN : 0 < N)
    (hctrl : Covered W φ m B J R N) (hs : ActiveCenter W φ m B J R N n w)
    (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ)) (halarm : s.SiteAlarms J R)
    (p : s.Shot (-N/100)) (h : s.Room w) :
    let v := reverseVelocity (r₀) w.2.1.2.1 X
    h.Exclusion (s.grid.firstFace (-N/100)) (crudePrice m) ∧
      p.RefMotions h v (Shot.Rate (direction v) A (Real.exp (-A/9)) (-N/100)) := by
  intro v
  have hp : w ∈ Plate β J A := by rw [ha];exact hs.2.plate hctrl.positive hN
  have h₁ : -w.1 ≤ 2*N := hs.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
    (by fun_prop) continuousAt_const (fun h => h.top.trans h.short)
  have hy : -N/100 ≤ -β*(-w.1) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ q.beta.le,mul_le_mul_of_nonneg_right d.small hN.le,hN]
  have hy' := hy.trans (mul_le_mul_of_nonpos_left hp.1 (neg_nonpos.mpr q.beta.le))
  have hs' := before_heat (s:=s) d.small hN hctrl hs hn ha
  have hE := center_exclusion d.small hctrl hs hn ha d.room h
  have ha' : -Critical.Budget.a*A ≤ -N/100 := by
    unfold Critical.Budget.a
    linarith only [d.fit.low]
  exact ⟨hE,d.measure_to hr hk (Prefix.refl s) hx hv hlo hhi d.small (ht.absorb _ hc)
    hrelay hd.main d.room p ha' hs' h hE halarm hp hy' hs' (h.before_cells hy)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
