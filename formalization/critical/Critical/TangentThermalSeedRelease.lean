import Critical.TangentThermalPreopening
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSeedReleaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


variable {r n : ℕ} {t : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem released_source (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (z : ℕ → Ω) (x : UnitTorus) :
    ‖a.G z (Shot.markedSource a x)‖ ≤ (heatPeak/β)/a.S := by
  have hh : ‖a.G z‖ ≤ a.S/β := (a.solve z).choose_spec.2
  have hp := a.positive
  have hb := a.pos
  exact ((a.G z).le_opNorm _).trans ((mul_le_mul hh (heat_source a hu x)
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp;ring))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem change_control (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1)
    (U V : (ℕ → Ω) → Op) (z : ℕ → Ω) (p : Ends) :
    ‖Shot.changeJet a U V p z‖ ≤ ((heatPeak/β)/a.S)^2 * ‖V z-U z‖ := by
  have hv := released_source a hu z p.1
  have hw := released_source a hu z p.2
  unfold Shot.changeJet
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul hv
    (((V z-U z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans hv)).trans_eq (by ring))

theorem early_budget (β : ℝ) (o : ℕ) :
    ∀ᶠ A : ℝ in atTop, ∀ {τ S H : ℝ}, 0 < τ → 0 < S → 0 ≤ H → S ≤ A^o * τ →
      ((heatPeak/β)/S)^2 * (2*Real.exp (A/25600)*H/τ) ≤ Real.exp (A/4000)*H/S^3 := by
  let c : ℝ := 1/4000-1/25600
  have hc : 0 < c := by unfold c;norm_num
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑o:ℝ) c hc).const_mul
    (2*(heatPeak/β)^2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with A ha τ S H hτ hs hh he
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_one (Real.exp_pos _)] at ha
  have hu : 2*(heatPeak/β)^2*S/τ ≤ Real.exp (c*A) :=
    (div_le_iff₀ hτ).mpr (((mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 2*(heatPeak/β)^2)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right ha hτ.le))
  calc
    _ = (2*(heatPeak/β)^2*S/τ)*Real.exp (A/25600)*H/S^3  := by
      generalize heatPeak / β = κ
      field_simp
      ring
    _ ≤ Real.exp (c*A)*Real.exp (A/25600)*H/S^3 := by gcongr
    _ = _ := by rw [← Real.exp_add,show c*A + A/25600 = A/4000 by unfold c;ring]

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ] in
theorem release_supply (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1)
    (V : (ℕ → Ω) → Op) (p : Ends) {L : ℝ} (h : Capped μ 16 V L) :
    Capped μ 16 (Shot.changeJet a 0 V p) (((heatPeak/β)/a.S)^2 * L) := by
  refine h.weighted (sq_nonneg _) (.of_forall fun z => ?_)
  simpa only [Pi.zero_apply,sub_zero] using change_control a hu 0 V z p

end Board
end Gauge
end Critical.Shield.Method.Vary
