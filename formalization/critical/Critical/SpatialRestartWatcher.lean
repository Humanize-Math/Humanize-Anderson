import Critical.SpatialRestartMonitor
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartWatcherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartWatcherSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartWatcherBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartWatcherVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

theorem watch {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hd : d.SensorLine) (hs : d.DecisionSignals) (X : TangentV)
    (ha : 512 ≤ A) (hu : rad k^2 ≤ A^f * s.grid.t (b.cut+1))
    {D' u Z : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ u) (hp : FrozenWindow s f n u K η C ε D' κ l)
    (hc : Cloud.CompactPast s.grid (fun l => (h₀).frozenMask l z) (ind k) n f A)
    (hv : d.DeepVacant hk hi z x)
    (hF : (h₀).FrozenFollows z (forward (r₀) w.2.1.2.1 X)
      (fun j => d.supplied X (hi.trans hk) j z) (ind i) (ind k))
    (hZ : b.RawAt X z Z) {D : ℝ} (hD : 0 ≤ D)
    (hT : ∀ p ∈ probeWindow x (256*(Rk)), ‖Reading.report b.face.positive (b.shifted X z) p‖ ≤ D)
    {g : ℕ} (hg : g ∈ Finset.Ico (ind i) (ind k)) {a : UnitTorus} (hy : dist a x ≤ 4*(Rk)) :
    |d.pastRate (hi.trans hk) X g z a| ≤ responseGain m * monitor A η Z D f n := by
  have hr := d.fit.pos hk
  have hA := s.pos
  have h₁ : rad k ≤ Rk := le_mul_of_one_le_left hr.le (by nlinarith only [ha] : 1 ≤ A^2)
  have h₂ : 0 ≤ Z := (norm_nonneg _).trans hZ.1
  have hn : 0 ≤ monitor A η Z D f n := by unfold monitor; positivity
  rcases lt_or_ge (s.grid.t (g+1)) (A*s.grid.t (b.cut+1)) with ht|ht
  · rw [b.dormant hd hs hv hg ht X a (by linarith only [hy,h₁,hr]),abs_zero]
    exact mul_nonneg (responseGain_nonneg _) hn
  · have hg' := (Finset.mem_Ico.mp hg).2
    rw [pastRate,hd.rate g (hg'.trans (d.restart_level_open hk))]
    refine (h₀).frozen_local_sensor z _ _ hn a fun y h => ?_
    exact b.monitor_bound hd hs X ha hu he hb hp hc hv hF hZ hD hT hg' ht (by
      linarith only [dist_triangle y a x,hy,h,d.front_radius hk hg',h₁,hr])

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem inner_ball {hk : k ≤ endIndex} {hi : i ≤ k} (_b : d.Clearing hk hi)
    (ha : 512 ≤ A) (hl : M*Real.log N + 1 ≤ A^2)
    {p : PT} (hp : p ∈ Shot.cube (rad k) (M*Real.log N) x) {g : ℕ}
    (hg : g ∈ Finset.Ico (ind i) (ind k)) {a : UnitTorus}
    (he : dist a p.2 ≤ A^2/4*Real.sqrt (radiusTime (Real.log (rad k))) + Real.sqrt (s.grid.t (g+1))) :
    dist a x ≤ 4*(Rk) := by
  have hr := d.fit.pos hk
  have h₁ : rad k ≤ Rk := le_mul_of_one_le_left hr.le (by nlinarith only [ha] : 1 ≤ A^2)
  rw [radiusTime,Real.exp_log hr,Real.sqrt_sq hr.le] at he
  obtain ⟨hl₁,hl₂⟩ := hp
  have hh := dist_triangle p.2 p.1 x
  rw [dist_comm p.2 p.1] at hh
  linarith only [hl₁,hl₂,hh,dist_triangle a p.2 x,he,h₁,hr,
    mul_le_mul_of_nonneg_right hl hr.le,d.front_radius hk (Finset.mem_Ico.mp hg).2]

end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
