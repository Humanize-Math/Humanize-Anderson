import Critical.SpatialRestartApply
import Critical.TangentSlotPulseLegs
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartMotionVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

/-- The constants in the deterministic thermal restart only depend on
the geometric plan, independently of the noise and both time grids. -/
structure LegRule (q : Plan β) where
  L : ℝ
  κ : ℝ
  γ : ℝ
  hL : 0 < L
  hκ : 0 < κ
  hγ : 0 < γ
  solve : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i j : ℕ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j),
      2 ≤ A → Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 →
      let b := h.contact (hi.trans hj) hu
      let a := h.contact hj ht
      4*b.S ≤ a.S → ∀ (z : ℕ → Ω) (x : UnitTorus),
      h.Vacant z x (A^2*Real.exp t) (2*(b.S/16)) i j →
      ∃ g, LocalLeg (Shot.warm_pos b.positive) g x (A^2*Real.exp t) κ (L*A/b.S^2) ∧
        ‖Shot.returned a b z (Shot.normalPulse a x)-g‖ ≤ L*A/b.S^2*Real.exp (-(γ*A^2))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem leg_rule (q : Plan β) : Nonempty (LegRule q) := by
  obtain ⟨L,κ,γ,hL,hκ,hγ,h⟩ := Room.pulse_legs q
  exact ⟨⟨L,κ,γ,hL,hκ,hγ,h⟩⟩

def VacantSlot (hk : k ≤ endIndex) (hi : i ≤ k) (z : ℕ → Ω) (x : UnitTorus) :=
  (h₀).Vacant z x (2*(A^2*rad k)) (2*((d.site (hi.trans hk)).S/16))
    (level s N θ i) (level s N θ k)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem vacant_transfer {hk : k ≤ endIndex} {hi : i ≤ k} {z : ℕ → Ω} {x y : UnitTorus}
    (h : d.VacantSlot hk hi z x) (hy : dist y x ≤ A^2*rad k) :
    (h₀).Vacant z y (A^2*rad k) (2*((d.site (hi.trans hk)).S/16))
      (level s N θ i) (level s N θ k) := by
  intro l hl ht a ha
  exact h l hl ht a ((dist_triangle a y x).trans (by linarith only [ha,hy]))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_pulse (g : LegRule q) (hk : k ≤ endIndex) (hi : i ≤ k)
    (ht : level s N θ i ≤ level s N θ k)
    (ha : 2 ≤ A) (hl : Alarm.Thermal.Slender (Real.log (rad k))) (hu : A^2*rad k ≤ 1)
    (hb : 4*(d.site (hi.trans hk)).S ≤ (d.site hk).S)
    {z : ℕ → Ω} {x y : UnitTorus}
    (h : d.VacantSlot hk hi z x) (hy : dist y x ≤ A^2*rad k) :
    let a := d.site hk
    let b := d.site (hi.trans hk)
    ∃ f, LocalLeg (Shot.warm_pos b.positive) f y (A^2*rad k) g.κ (g.L*A/b.S^2) ∧
      ‖Shot.returned a b z (Shot.normalPulse a y)-f‖ ≤
        g.L*A/b.S^2*Real.exp (-(g.γ*A^2)) := by
  have hh := g.solve (h₀) ht (s.scheduled d.fit d.small hk).bound
    (s.scheduled d.fit d.small (hi.trans hk)).arc (s.scheduled d.fit d.small hk).arc
    ha hl (by rwa [Real.exp_log (d.fit.pos hk)]) hb z y
  rw [Real.exp_log (d.fit.pos hk)] at hh
  exact hh (d.vacant_transfer h hy)

end Board
end Gauge
end Critical.Shield.Method.Vary
