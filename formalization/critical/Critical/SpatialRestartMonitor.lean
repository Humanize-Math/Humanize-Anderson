import Critical.SpatialRestartLamp
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartMonitorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartMonitorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartMonitorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartMonitorVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

/-- A bound for the whole interval at the raw operator scale. -/
def RawAt {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (X : TangentV) (z : ℕ → Ω) (Z : ℝ) : Prop :=
  ‖kinetic ((forward (r₀) w.2.1.2.1) X).2.1‖ ≤ Z ∧
  ‖b.shifted X z‖ ≤ Z ∧
  ∀ l ∈ Finset.Icc (ind i) (ind k), ‖d.supplied X (hi.trans hk) l z‖ ≤ Z

theorem RawAt.gap {hk : k ≤ endIndex} {hi : i ≤ k} {b : d.Clearing hk hi}
    {Z : ℝ} (h : b.RawAt X z Z)
    {l : ℕ} (hl : l ∈ Finset.Icc (ind i) (ind k)) (he :
      d.supplied X (hi.trans hk) (ind i) = d.force (hi.trans hk) (hi.trans hk) X) :
    ‖d.supplied X (hi.trans hk) l z - d.force (hi.trans hk) (hi.trans hk) X z‖ ≤ 2*Z := by
  rw [← he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.2.2 _ hl)
    (h.2.2 _ (Finset.mem_Icc.mpr ⟨le_rfl,(b.old.trans b.recent).le⟩)))

def monitor (A η Z D : ℝ) (f n : ℕ) :=
  (A^(f+2))^(6*n+7) * (A^(3*f+12)*D + Real.exp (-η*A)*(4*Z))

theorem monitor_bound {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hd : d.SensorLine) (hs : d.DecisionSignals) (X : TangentV)
    (ha : 512 ≤ A) (hu : rad k^2 ≤ A^f * s.grid.t (b.cut+1))
    {D' u Z : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ u) (hp : FrozenWindow s f n u K η C ε D' κ l)
    (hc : Cloud.CompactPast s.grid (fun l => (h₀).frozenMask l z) (ind k) n f A)
    (hv : d.DeepVacant hk hi z x)
    (hF : (h₀).FrozenFollows z (forward (r₀) w.2.1.2.1 X)
      (fun j => d.supplied X (hi.trans hk) j z) (ind i) (ind k))
    (hZ : b.RawAt X z Z) {D : ℝ} (hD : 0 ≤ D)
    (hT : ∀ p ∈ probeWindow x (256*(Rk)), ‖Reading.report b.face.positive (b.shifted X z) p‖ ≤ D)
    {g : ℕ} (hg : g < ind k) (ht : A*s.grid.t (b.cut+1) ≤ s.grid.t (g+1))
    {y : UnitTorus} (hy : dist y x ≤ 8*(Rk)) :
    ‖(h₀).frozenVectorRate g z (forward (r₀) w.2.1.2.1 X)
      (d.supplied X (hi.trans hk) g z) y‖ ≤ monitor A η Z D f n := by
  have ht' := (s.grid.increasing hg (d.restart_level_open hk).le).trans (d.restart_front hk).1
  have hh := (h₀).frozen_cascade (hg.trans (d.restart_level_open hk)) (b.strict ht)
    z (forward (r₀) w.2.1.2.1 X) (fun j => d.supplied X (hi.trans hk) j z)
    he hb hp hg.le ht (ht'.trans hu) hc y (b.inner hs hv hg hy)
    (fun j hj => hF j (Finset.Ico_subset_Ico b.old.le hg.le hj))
    (fun j hj => hZ.2.2 j (Finset.Icc_subset_Icc b.old.le hg.le hj))
  dsimp only at hh
  rw [← hd.contact b.cut b.open_cut] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add
    (b.lamp ha hu hg hy hD hT) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    (pow_nonneg (pow_nonneg s.pos.le _) _))
  change ‖kinetic ((forward (r₀) w.2.1.2.1) X).2.1‖ + ‖b.shifted X z‖ + 2*Z ≤ 4*Z
  linarith only [hZ.1,hZ.2.1]

end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
