import Critical.TangentSlotPulseParticle
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseNoiseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseNoiseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

def pulseLine (a : Contact (ℕ → Ω) β) (l : ℕ) (z : ℕ → Ω)
    (p : Ends) : D₀ →L[ℝ] ℂ :=
  let v := fun x => a.G z (normalPulse a x)
  (((innerSL ℂ (v p.1)).comp
     (ContinuousLinearMap.apply ℂ UnitTorusL2 (v p.2))).restrictScalars ℝ).comp
    ((h₀).jointRate (π₀) l z)

def pulseLinePrice (q : Plan β) (l : ℕ) (C D : ℝ) :=
  8*C+l*(pulseConst/β)*q.setup.M*C*D

private theorem pulse_scale_pair (f g : H₀) (T : UnitTorusOperator) (hS : 0 < S)
    (hh : ‖⟪((S^2:ℝ):ℂ) • f,T (((S^2:ℝ):ℂ) • g)⟫_ℂ‖ ≤ G*S) :
    ‖⟪f,T g⟫_ℂ‖ ≤ G/S^3 := by
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
  rw [le_div_iff₀ (pow_pos hS _)]
  exact le_of_mul_le_mul_right (by convert hh using 1;ring) hS

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_line_bound (a : Contact (ℕ → Ω) β) (p : Ends) (z : ℕ → Ω)
    (hE : (h₀).EnergyBound (π₀) l D z) (hl : l ≤ s.grid.k)
    (hn : (⌊A⌋₊:ℝ) ≤ A) (h₁ : 1 ≤ (⌊A⌋₊:ℝ))
    (ht : s.grid.t l ≤ a.S) (hu : a.S ≤ 1) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (ha : HeatCharge a z s.startTime A C pulseConst)
    (hm : (h₀).frozenNoise (π₀) l z = (h₀).jointRate (π₀) l z) :
    ‖d.pulseLine a l z p‖ ≤ pulseLinePrice q l C D/a.S^3 := by
  have hs := a.positive
  have hb := q.beta
  have hM := q.setup.nonneg
  have hc := pulse_const_nonneg
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by unfold pulseLinePrice;positivity)
  intro u he
  have hg (x : UnitTorus) := ha _ (pulse_particle_bound a hu x) (pulse_particle_sup a hu x)
  have he' : ‖a.G z (pulseParticle a p.1)‖ ≤ pulseConst/β*a.S := by
    refine ((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 _).trans ?_
    refine (mul_le_mul_of_nonneg_left (pulse_particle_bound a hu p.1)
      (div_pos hs hb).le).trans_eq ?_
    ring
  have hf := ledger_pair hE hl hn h₁ hs ht hC (hg p.1) (hg p.2) he' he.le
  rw [hm,pulseParticle,pulseParticle,map_smul,map_smul] at hf
  exact pulse_scale_pair _ _ _ hs hf

end Board
end Gauge
end Critical.Shield.Method.Vary
