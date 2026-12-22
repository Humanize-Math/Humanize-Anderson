import Critical.TangentSlotReturn
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotSeedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSeedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

def seedWarm (N A θ : ℝ) (w : Input) (X : TangentV) (a : Contact (ℕ → Ω) β)
    (p : PT) (z : ℕ → Ω) : ℂ :=
  let v := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  ((a.base^2:ℝ):ℂ)*⟪Shot.normalPulse a p.1,Shot.sandwich a z v.2.1 0 (Shot.normalPulse a p.2)⟫_ℂ

theorem pulse_origin (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k)
    (p : PT) (z : ℕ → Ω) :
    let a := (h₀).contact hi.le (s.grid.arc_right i)
    d.pulseRead hk X hi p z =
      ((a.S^3:ℝ):ℂ)*(seedWarm N A θ w X a p z -
        pulseChange a 0 (d.supplied X hk i) p z) := by
  intro a
  let v := forward (r₀) w.2.1.2.1 X
  let D := d.supplied X hk i
  simp only [pulseRead,report_normal,seedWarm,pulseChange,Pi.zero_apply]
  rw [Shot.entry,Shot.entry,ContinuousLinearMap.zero_apply,add_zero,sub_zero,inner_add_right]
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_norm (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖normalPulse a x‖ ≤ (2*Reading.pulseCost)/a.S^2 := by
  have ha := a.positive
  have hb := a.base_pos
  have hh : a.base⁻¹ ≤ 2/a.S := by
    rw [le_div_iff₀ ha, inv_mul_le_iff₀ hb, mul_comm]
    exact Reading.base_lower a hu
  rw [normalPulse,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul hh (Reading.pulse_budget a hu x) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [div_mul_div_comm, sq])

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_propagate (N A θ : ℝ) (w : Input) {L K : ℝ} (X : TangentV) (a : Contact (ℕ → Ω) β)
    (p : PT) (z : ℕ → Ω) (hu : a.S ≤ 1) (hm : ‖a.b.V z‖ ≤ L)
    (hf : ∀ x, ‖Shot.normalPulse a x‖ ≤ K/a.S^2) :
    ‖seedWarm (N:=N) (A:=A) (θ:=θ) (w:=w) X a p z‖ ≤
      (4/β^2*K^2)*8*(β+L*a.S+1)*
        ‖Trajectory.Body.kinetic (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).2.1‖/a.S^3 := by
  have hb : a.base^2 ≤ a.S^2 := by
    apply pow_le_pow_left₀ a.base_pos.le
    rw [a.base_eq]
    linarith only [Real.add_one_le_exp (-a.S)]
  have hs := a.positive
  let v := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hp := Reading.short_sandwich a z hu hm v.2.1 0
  rw [norm_zero,mul_zero,add_zero] at hp
  unfold seedWarm
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul hb ((norm_inner_le_norm _ _).trans (mul_le_mul (hf p.1)
    (((Shot.sandwich a z v.2.1 0).le_opNorm _).trans
      (mul_le_mul hp (hf p.2) (norm_nonneg _) ((norm_nonneg _).trans hp)))
    (norm_nonneg _) ((norm_nonneg _).trans (hf p.1)))) (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  unfold v
  have hβ := a.pos
  field_simp
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
