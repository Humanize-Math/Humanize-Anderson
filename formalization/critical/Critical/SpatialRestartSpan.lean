import Critical.SpatialRestartChoice
import Critical.OriginMaskBudget
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartSpanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartSpanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartSpanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartSpanVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_terminal (hj : j < endIndex) (hl : l ∈ between s N θ j) :
    s.grid.t (l+1) ≤ A*rad (j+1)^2 :=
  (s.grid.increasing (Nat.succ_le_succ (Finset.mem_Ico.mp hl).2.le)
    (d.restart_level_open hj)).trans (d.level_bound hj)

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_sensor_size (hj : j < endIndex) (hl : l ∈ between s N θ j) :
    0 < sensorRadius s l ∧ sensorRadius s l/4 ≤ 1 := by
  have ha := s.pos
  have hp := s.grid.pos (l+1)
  have he : 1 ≤ A := d.fit.positive.le.trans d.fit.low
  have hr : rad (j+1)^2 ≤ 1 := by
    refine pow_le_one₀ (d.fit.pos hj).le ?_
    have hh := (Real.log_le_iff_le_exp (d.fit.pos hj)).mp (d.radius_upper hj)
    exact hh.trans (Real.exp_le_one_iff.mpr (by linarith only [s.pos]))
  unfold sensorRadius
  refine ⟨by positivity, (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans ?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(d.slot_terminal hj hl).trans ?_⟩
  rw [←pow_mul]
  exact (mul_le_of_le_one_right ha.le hr).trans (le_self_pow₀ he (by decide))

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_late (g : Regime C N θ) (hj : j < endIndex)
    (hl : l ∈ between s N θ j) (hA : Room.startFactor B ≤ A) {r : ℕ}
    (ht : A^f * s.grid.t 0 < s.grid.t (l+1))
    (hf : 4*r+3 ≤ f) : r ≤ j := by
  have ha := s.pos
  have he : 1 ≤ A := d.fit.positive.le.trans d.fit.low
  have hτ : 0 < s.startTime := s.startTime_pos
  have hh : rad 0^2 ≤ A^2*s.grid.t 0 := by
    rw [s.grid.start]
    refine ((div_le_iff₀ hτ).mp (Room.radius_ratio s d.fit)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA ha.le) hτ.le
  by_contra! h
  have hs : 4*(j+1)+3 ≤ f := by omega
  have hv := d.fit.site_ratio g (Nat.zero_le _) hj
  rw [Nat.sub_zero,Nat.succ_eq_add_one] at hv
  apply not_lt_of_ge _ ht
  refine (d.slot_terminal hj hl).trans ((mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_left hh (by positivity))) ha.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he hs) (s.grid.pos _).le)
  rw [pow_add A (4*(j+1))]
  exact le_of_eq (by ring)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_compare (g : Regime C N θ) (hk : k ≤ endIndex)
    (hi : i ≤ k) (hi' : i < k) {r : ℕ} (hr : k ≤ i+r) :
    4*(d.site (hi.trans hk)).S ≤ (d.site hk).S ∧
      (d.site hk).S/(d.site (hi.trans hk)).S ≤ A^(4*r) := by
  have he := d.fit.positive.le.trans d.fit.low
  rw [div_le_iff₀ (d.site (hi.trans hk)).positive, d.site_time,d.site_time]
  constructor
  · have hh := (d.restart_slot_gap g (hi'.trans_le hk)).trans (d.fit.site_le g hi' hk)
    have hu := d.fit.pos (hi.trans hk)
    nlinarith only [pow_le_pow_left₀ (by positivity) hh 2]
  exact (d.fit.site_ratio g hi hk).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ he (Nat.mul_le_mul_left 4 (by omega))) (sq_nonneg _))

end Board
end Gauge
end Critical.Shield.Method.Vary
