import Critical.TangentSlotSlopePrice
import Critical.TangentQuarticPair
import Critical.SpatialRestartFourthPulse
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticJointRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance quarticJointRateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance quarticJointRateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)


open Spatial
variable {S G : ℝ} {D : ℝ}


def dualPrice (q : Plan β) (l : ℕ) (C D : ℝ) :=
  8*C+l*q.setup.M*C*D

private theorem dual_scale_pair (f g : H₀) (T : UnitTorusOperator) (hS : 0 < S)
    (hh : ‖⟪((S^2:ℝ):ℂ) • f,T (((S^2:ℝ):ℂ) • g)⟫_ℂ‖ ≤ G*S) :
    ‖⟪f,T g⟫_ℂ‖ ≤ G/S^3 := by
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
  rw [le_div_iff₀ (pow_pos hS _)]
  exact le_of_mul_le_mul_right (by convert hh using 1;ring) hS

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem dual_line_bound (a : Contact (ℕ → Ω) β) (p : Ends) (z : ℕ → Ω)
    (hE : (h₀).EnergyBound (π₀) l D z) (hu : a.S ≤ 1) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (ha : HeatPower a z C pulseConst)
    (hm : (h₀).frozenNoise (π₀) l z = (h₀).jointRate (π₀) l z) :
    ‖d.pulseLine a l z p‖ ≤ dualPrice q l C D/a.S^3 := by
  have hs := a.positive
  have hM := q.setup.nonneg
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by unfold dualPrice;positivity)
  intro u he
  have hg (x : UnitTorus) := ha _ (pulse_particle_bound a hu x) (pulse_particle_sup a hu x)

  have hf := soft_pair hE hs hC hD (hg p.1) (hg p.2) he.le
  rw [hm,pulseParticle,pulseParticle,map_smul,map_smul] at hf
  exact dual_scale_pair _ _ _ hs hf

theorem dual_line_price (q : Plan β) (hθ : 0 < θ) :
    ∀ᶠ A in atTop, ∀ {l : ℕ}, (l:ℝ) ≤ q.setup.loss.K*A →
      dualPrice q l (Real.exp (A^(θ/8))) (Real.exp (A^(θ/8))) ≤ Real.exp (A^(θ/4)) := by
  let L := q.setup.M
  let K := q.setup.loss.K
  have hm := q.setup.nonneg
  have hL : 0 ≤ L := by unfold L; positivity
  have hn : 0 < θ/8 := by positivity
  filter_upwards [Room.PlaneCost.power_cost (8+K*L) hn,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hn).eventually (eventually_ge_atTop 3)] with A hc ha hu l hl
  have hA := zero_lt_one.trans_le ha
  have hh : 1 ≤ Real.exp (A^(θ/8)) := Real.one_le_exp_iff.mpr (by positivity)
  have he : 8+l*L ≤ Real.exp (A^(θ/8)) := by
    refine le_trans ?_ hc
    have hi := mul_le_mul_of_nonneg_right hl hL
    unfold K
    linarith only [hi,ha]
  let Z := Real.exp (A^(θ/8))
  have hz : 0 < Z := Real.exp_pos _
  calc
    _ ≤ (8+l*L)*Z*Z := by
      unfold dualPrice L
      change 8*Z + l*q.setup.M*Z*Z ≤ _
      have hu' : Z ≤ Z*Z := le_mul_of_one_le_right hz.le hh
      linarith only [hu']
    _ ≤ Z*Z*Z := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hz.le) hz.le
    _ ≤ _ := by
      unfold Z
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
        show θ/4=θ/8+θ/8 by ring,Real.rpow_add hA]
      nlinarith only [hu]

end Board
end Gauge
end Critical.Shield.Method.Vary
