import Critical.SpatialRestartAtom

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartResponseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartResponseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "rslot" => level s N θ k
local notation "T₀" => (2*(|M*Real.log N|+1))^4

/-- Only heat responses and quadratic energy of the inserted fields are
needed outside the discarded event. -/
theorem short_response (hk : k ≤ endIndex) (X : TangentV) (b : d.WideGuard hk i D)
    (x : UnitTorus) (hn : 1 ≤ (⌊A⌋₊:ℝ)) (hd : m.dependency ≤ A)
    (hm : ∀ z, (h₀).frozenNoise (π₀) (rslot) z = (h₀).jointRate (π₀) (rslot) z)
    (hr : A^3 * rad k / 14 ≤ 1) (hu : rad k ≤ 1) (hκ : 0 ≤ κ)
    (h : ∀ z, BoundPulse (d.site hk) z (rad k) κ C)
    (hs : 224*(|M*Real.log N|+1) ≤ A^3)
    (hg : ∀ z, ‖(h₀).jointRate (π₀) (rslot) z‖ ≤ Real.exp (u*A))
    (hf : (T₀)*8*C^2 * Real.exp (u*A + -(κ*A^3/336)) ≤ ε)
    {G : ℝ} (hC : 1 ≤ K) (hR : 0 ≤ R)
    (ht : (T₀) * (4*responsePrice q (rslot) K R) ≤ G)
    (he : ∀ᵐ z ∂ν₀, z ∉ E → (h₀).frozenGood (rslot) z ∧
      (h₀).EnergyBound (π₀) (rslot) R z ∧ HeatCharge (d.site hk) z s.startTime A K probeConstant) :
    d.ShortResponse hk X i D x E G ε := by
  have hw : s.grid.t (rslot) ≤ (d.site hk).S :=
    (s.grid.onArc (s.scheduled d.fit d.small hk).bound (s.scheduled d.fit d.small hk).arc).before
  filter_upwards [d.inactive_terms hk X b x hn hd hm,he] with z hz ha
  intro hE
  obtain ⟨hl,hh,hq⟩ := ha hE
  refine ⟨(d.line_energy hk x z hh hw hC hR hn hq (hm z)).trans ht,?_⟩
  filter_upwards [hz hl] with t hp
  intro e he hmiss
  exact (d.muted_line hk x z _ (hp e he hmiss) hr hu hκ (h z) hs (hg z)).trans
    (mul_le_mul_of_nonneg_right hf (norm_nonneg _))

end Board
end Gauge
end Critical.Shield.Method.Vary
