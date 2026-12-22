import Critical.SpatialRestartSupport
import Critical.SpatialRestartWarm
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartFacingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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




local instance spatialRestartFacingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartFacingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartFacingVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


def face {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) := (h₀).contact b.open_cut.le (s.grid.arc_right b.cut)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem face_time {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) : b.face.S = s.grid.t (b.cut+1) := by
  change RealAxis.HeatSymbol.time (-s.grid.logPoint (b.cut+1)) = _
  rw [Mesh.logPoint_time,min_eq_left b.open_cut]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem time_identity {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) :
    radiusTime (s.grid.logPoint (b.cut+1)) = s.grid.t (b.cut+1) := by
  have hh := s.grid.logPoint_time (b.cut+1)
  rw [min_eq_left b.open_cut,RealAxis.HeatSymbol.time,neg_neg] at hh
  exact hh

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem radius_eq {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) : Real.exp (s.grid.logPoint (b.cut+1)) = Real.sqrt (s.grid.t (b.cut+1)) := by
  rw [←b.time_identity]
  exact (Real.sqrt_sq (Real.exp_pos _).le).symm

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem radius_le {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) : Real.exp (s.grid.logPoint (b.cut+1)) ≤ rad k := by
  rw [b.radius_eq]
  exact front_radius (d:=d) hk b.recent

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slender {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) (hs : Alarm.Thermal.Slender (Real.log (rad k))) :
    Alarm.Thermal.Slender (s.grid.logPoint (b.cut+1)) := by
  have hh := b.radius_le.trans_eq (Real.exp_log (d.fit.pos hk)).symm
  exact ⟨hh.trans hs.1,(mul_le_mul_of_nonneg_left hh (by positivity)).trans hs.2⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) (g : LegRule q) (ha : 2 ≤ A) (hs : Alarm.Thermal.Slender (Real.log (rad k)))
    (hu : 256*(Rk) ≤ 1) (hv : d.DeepVacant hk hi z x)
    {p : UnitTorus} (hp : dist p x ≤ 256*(Rk)) :
    let a := d.site (hi.trans hk)
    let D := (Real.exp (g.κ/12)*g.L)*A/a.S^2
    ∃ f, LocalLeg (Shot.warm_pos a.positive) f p (256*(Rk)) (g.κ/12) D ∧
      ‖Shot.returned b.face a z (Shot.normalPulse b.face p)-f‖ ≤
        D*Real.exp (-(g.γ*A^2)) := by
  intro a D
  have he : A^2*Real.exp (s.grid.logPoint (b.cut+1)) ≤ 256*(Rk) :=
    (mul_le_mul_of_nonneg_left b.radius_le (sq_nonneg _)).trans
      (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (d.fit.pos hk).le) (by norm_num))
  have hl := g.solve (h₀) b.old.le b.open_cut.le (s.scheduled d.fit d.small (hi.trans hk)).arc
    (s.grid.arc_right b.cut) ha (b.slender hs) (he.trans hu) (b.time.trans_eq b.face_time.symm) z p
  rw [b.radius_eq] at hl he
  obtain ⟨f,hf,hf'⟩ := hl (b.cool hv hp)
  have hc : 0 < A := s.pos
  have ht := s.grid.pos (b.cut+1)
  have hL := g.hL
  have hk' := g.hκ
  have hD : D = Real.exp (g.κ/12)*(g.L*A/a.S^2) := by unfold D; ring
  rw [hD]
  refine ⟨f,hf.enlarge (by positivity) he hu hk'.le,hf'.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp_iff.mpr (by positivity))) (Real.exp_pos _).le
end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
