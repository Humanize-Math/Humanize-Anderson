import Critical.SpatialRestartWatcher
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
set_option Elab.async false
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

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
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




local instance spatialRestartTerminalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartTerminalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartTerminalVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing

open Shot

theorem terminal {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (X : TangentV) (g : Regime C N θ)
    (ha : 512 ≤ A) (hl : M*Real.log N + 1 ≤ A^2) (hu : rad k^2 ≤ A^f * (d.site (hi.trans hk)).S)
    {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg (d.site hk) z x (A/2) D γ) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) →
      ∀ Z : ℝ, b.RawAt X z Z → ∀ x : UnitTorus, ∀ T : ℝ, 0 ≤ T →
      (∀ j ∈ Finset.Ico (ind i) (ind k), ∀ y, dist y x ≤ 4*(Rk) →
        |d.pastRate (hi.trans hk) X j z y| ≤ T) →
      ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x, ‖d.oldDifference hk hi X z p‖ ≤
        2*D^2*(q.setup.M*A^f*((q.setup.loss.K*A)*T))+
          D^2*Real.exp (-(γ*(A/2)^2))*(2*Z) := by
  let c := s.scheduled d.fit d.small hk
  have hS : radiusTime (Real.log (rad k)) ≤ A^f*(d.site (hi.trans hk)).S := by
    rwa [radiusTime,Real.exp_log (d.fit.pos hk)]
  filter_upwards [d.pulse_narrow (hi.trans hk) X g c.bound c.arc
    (b.old.trans b.recent).le hS hD hγ hw] with z hz hsafe Z hZ x T hT hbound p hp
  have hm := hz hsafe p (fun _ => T) (fun _ _ => hT)
    (fun j hj y hy => hbound j hj y (b.inner_ball ha hl hp hj hy))
  change ‖Reading.jump (d.site hk) z
    (d.supplied X (hi.trans hk) (ind k) z-d.force (hi.trans hk) (hi.trans hk) X z) p‖ ≤
    2*D^2*(q.setup.M*A^f*(∑ _j ∈ Finset.Ico (ind i) (ind k), T))+
      D^2*Real.exp (-(γ*(A/2)^2))*‖d.supplied X (hi.trans hk) (ind k) z-
        d.force (hi.trans hk) (hi.trans hk) X z‖ at hm
  have hg := hZ.gap (Finset.mem_Icc.mpr ⟨(b.old.trans b.recent).le,le_rfl⟩)
    (d.supplied_at (hi.trans hk) (hi.trans hk) X)
  rw [oldDifference,← d.supplied_at hk (hi.trans hk) X]
  refine hm.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg q.setup.nonneg (pow_nonneg s.pos.le _)))
    (by positivity)) (mul_le_mul_of_nonneg_left hg (by positivity)))
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ((Nat.sub_le _ _).trans
    (d.restart_level_open hk).le)).trans s.grid.count) hT

end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
