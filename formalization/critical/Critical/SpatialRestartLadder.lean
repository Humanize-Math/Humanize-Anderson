import Critical.SpatialRestartProrate
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartLadderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartLadderSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartLadderBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartLadderVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem restart_level_open (hk : k ≤ endIndex) : ind k < s.grid.k := by
  have hh := (s.scheduled d.fit d.small hk).arc.1
  by_contra! h
  have ht := (s.grid.logPoint_mono h).trans (hh.trans (d.radius_upper hk))
  have hs : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  linarith only [hs,s.pos,ht,mul_le_mul_of_nonneg_right d.small s.pos.le]

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem level_square (hk : k ≤ endIndex) {l : ℕ} (hl : ind k ≤ l) (hu : l < s.grid.k) :
    (rad k)^2 ≤ s.grid.t (l+1) := by
  have hw := (s.scheduled d.fit d.small hk).arc.2.trans
    (s.grid.logPoint_mono (Nat.succ_le_succ hl))
  have hh : RealAxis.HeatSymbol.time (-(Real.log (rad k))) ≤ RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
    rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) 2
  rw [s.grid.logPoint_time,min_eq_left hu,RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos hk)] at hh
  exact hh

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem level_bound (hk : k ≤ endIndex) : s.grid.t (ind k + 1) ≤ A*(rad k)^2 := by
  let p := s.scheduled d.fit d.small hk
  have hh := (s.grid.onArc p.bound p.arc).before
  change s.grid.t (ind k) ≤ RealAxis.HeatSymbol.time (-Real.log (rad k)) at hh
  rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos hk)] at hh
  have hu : 1 + q.setup.g ≤ A := by linarith only [q.setup.step,q.setup.small,s.large]
  exact (s.grid.step _ (d.restart_level_open hk)).2.trans (mul_le_mul hu hh (s.grid.pos _).le s.pos.le)

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_radius_edge (g : Regime C N θ) (hj : j < endIndex)
    (hl : l ∈ between s N θ j) (hk : k ≤ j) :
    rad k ≤ Real.sqrt (s.grid.t (l+1)) :=
  (d.fit.site_le g hk hj.le).trans (Real.le_sqrt_of_sq_le
    (d.level_square hj.le (Finset.mem_Ico.mp hl).1 (d.between_lt hj hl)))

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_spacing (g : Regime C N θ) (hj : j < endIndex)
    (hl : l ∈ between s N θ j) (hk : k ≤ j)
    (hN : 4 ≤ N) (hi : i + (pdepth θ 32+1) ≤ k) :
    A^11*Real.sqrt (s.grid.t (ind i+1)) ≤ sensorRadius s l ∧
      A^2*(A^2*rad k) ≤ A^25*(sensorRadius s l/4) := by
  have ha := (hN.trans d.fit.low)
  have ha₁ : 1 ≤ A := by linarith
  have h₀' := d.fit.pos (j:=i) (by omega)
  have ht : A^32*rad i ≤ rad k := by
    by_contra! h
    have hu := span_depth d.fit (by linarith) (hk.trans hj.le) (by omega) h.le
    omega
  have hA := s.pos
  have hu : Real.sqrt (s.grid.t (ind i+1)) ≤ A*rad i := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (d.level_bound (k:=i) (by omega)).trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hv := d.slot_radius_edge g hj hl hk
  unfold sensorRadius
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
      (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring)) (ht.trans hv)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
    (sq_nonneg _)).trans ?_
  rw [show A^25*(Real.sqrt (s.grid.t (l+1))/A^20/4) =
      A^2*(A^2*Real.sqrt (s.grid.t (l+1)))*(A/4) by field_simp; ring]
  exact le_mul_of_one_le_right (by positivity) (by linarith)

end Board
end Gauge
end Critical.Shield.Method.Vary
