import Critical.SpatialRestartFar
import Critical.TangentStartTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartAtomFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartAtomSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartAtomBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {N A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
        Spatial.Small (Tangent.Radii.radius N A θ k) →
        ∀ z, BoundPulse (d.site hk) z (Tangent.Radii.radius N A θ k) κ C := by
  obtain ⟨κ,C,hκ,hC,h⟩ := Spatial.heatAtom_solution (ℕ → Ω) q.beta
  refine ⟨κ,max (probeConstant/β) C,hκ,hC.trans (le_max_right _ _),?_⟩
  intro N A θ M s w d k hk hr z y
  let a := d.site hk
  let p := s.scheduled d.fit d.small hk
  let r := Tangent.Radii.radius N A θ k
  let t := Real.log r
  have he : Real.exp t = r := Real.exp_log (d.fit.pos hk)
  have he' : a.S = Real.exp t ^ 2 := (d.site_time hk).trans (congrArg (·^2) he.symm)
  have hu : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have hp : Decay.Prepared (a.b.V z) (Real.exp t) heatCost := d.room.self_of_nhds.prior_prepared p.bound p.arc (Real.exp_pos _) he' z
  have hs : Spatial.Small (Real.exp t) := he.symm ▸ hr
  have heq : pulseUnit a y = Spatial.heatAtom t y := by
    unfold pulseUnit Reading.pulse Spatial.heatAtom
    congr 1
    · rw [he']
    congr 2
  constructor
  · have hb := ((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 (pulseUnit a y)).trans
      (mul_le_mul_of_nonneg_left (pulse_unit_norm a hu y) (div_pos a.positive q.beta).le)
    exact hb.trans ((le_of_eq (by ring : a.S/β * probeConstant = probeConstant/β*a.S)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) a.positive.le))
  have hh := h hs d.room.self_of_nhds.cube a z rfl he' hp y
  rw [←heq,he,←show a.S = r^2 from d.site_time hk] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) a.positive.le)

end Board
end Gauge
end Critical.Shield.Method.Vary
