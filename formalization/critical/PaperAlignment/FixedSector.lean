import PaperAlignment.FixedRitz
import PaperAlignment.FixedSlot

/-! Locality, uniform size and separation for one spatial cell. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

open Backheat
local notation "j₀" => g.grid.firstFace y
local notation "G₀" => matrixHeat (G x₀) (cube x₀ (And.left hx₀))
local notation "τ₀" => Contact.S (h.contact p.bound p.arc)
local notation "R₀" => reaction (Contact.b (h.contact p.bound p.arc)) t₀ (kinetic x₀)

open Strip Alarm.OffBall
local notation "m₀" => refSum (radiusTime y) (kinetic x₀) (0:Grid 4)
variable {n : ℕ}


theorem ref_stable (hj : g.grid.firstFace y < g.grid.k) (z : ℕ → Ω) {U : ℝ} (hu : 0 ≤ U) (hr : RefRitz g h p hx₀ U)
    (x : UnitTorus) (f : UnitTorusL2)
    (hp : ‖Decay.weight (screeningDistanceWeight x (Real.sqrt τ₀) 1) f‖ ≤ Real.exp 5)
    (z' : ℕ → Ω)
    (hh : ∀ a, ∀ b ∈ testing (h.slotWidth hj p.arc) x,
       (m.data W φ h.data.i g.grid j₀ (restore W z) a b).re =
       (m.data W φ h.data.i g.grid j₀ (restore W z') a b).re) :
    ‖R₀ z f - R₀ z' f‖ ≤ 3*τ₀*U := by
  have hδ : 0 < β/2 := half_pos q.beta
  exact OffBall.Source.Mark.stable (p.refStage h hx₀ z) (p.refStage h hx₀ z') hδ hu
    le_rfl le_rfl (by rw [zero_mul]; positivity) (hr z x f hp) (hr z' x f hp)
    (h.slot_form z z' hh)

theorem ref_cell_local (hj : g.grid.firstFace y < g.grid.k) {U : ℝ} (hu : 0 ≤ U) (hu' : U ≤ τ₀) (hr : RefRitz g h p hx₀ U)
    (z : ℕ → Ω) (x : UnitTorus) (f : UnitTorusL2) (hf : ‖f‖ ≤ 1)
    (hp : ‖Decay.weight (screeningDistanceWeight x (Real.sqrt τ₀) 1) f‖ ≤ Real.exp 5) :
    ‖⟪unitVector,R₀ z f⟫_ℂ‖ ≤ slotConst (β/2)*A^4*τ₀^2 := by
  have hδ : 0 < β/2 := half_pos q.beta
  have hS := (c₀).positive
  obtain ⟨u,h₁,h₂⟩ := p.ref_ritz_close h hx₀ z (mul_nonneg hδ.le (sq_nonneg _)) (hr z x f hp)
  rw [mul_div_cancel_left₀ _ hδ.ne',Real.sqrt_sq hu] at h₂
  refine slot_estimate (by linarith only [g.large]) hS (h.shot_unit hj p.arc) ?_ h₁
    (h₂.trans (mul_le_mul_of_nonneg_left hu' hS.le))
  have he : ‖R₀ z‖ ≤ τ₀/(β/2) := by
    refine ((p.secure_read h hx₀).solve z).2.trans_eq ?_
    rw [p.scan_time h]
    ring
  exact ((R₀ z).le_of_opNorm_le he f).trans
    (mul_le_of_le_one_right (div_nonneg hS.le (half_pos q.beta).le) hf)


end Shot
end Gauge
end Critical.Shield.Method.Vary
