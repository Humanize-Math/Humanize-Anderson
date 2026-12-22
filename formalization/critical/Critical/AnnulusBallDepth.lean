import Critical.AnnulusBallTangent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallDepthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

variable {i l o : ℕ}

def layers (θ : ℝ) (o : ℕ) := ⌈(2*(o:ℝ)+1)/θ⌉₊+1

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem origin_depth (hj : j < endIndex) (hl : l ∈ between s N θ j)
    (ht : s.grid.t (l+1) ≤ A^o*s.grid.t 0) : j + 1 ≤ layers θ o := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hA := s.pos
  have hs : ((rad j)^2) ≤ s.grid.t (l+1) := by
    have hu := (s.scheduled d.fit d.small hj.le).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
    have hl' : l+1 ≤ s.grid.k := d.between_lt hj hl
    rw [Mesh.logPoint,min_eq_left hl'] at hu
    exact (Real.le_sqrt (d.fit.pos hj.le).le (s.grid.pos _).le).mp
      ((Real.log_le_log_iff (d.fit.pos hj.le) (Real.sqrt_pos.mpr (s.grid.pos _))).mp hu)
  have he : rad j ≤ A^o * (r₀) := by
    apply le_of_sq_le_sq
    · rw [mul_pow]
      rw [s.grid.start] at ht
      exact hs.trans (ht.trans (mul_le_mul (le_self_pow₀ (one_le_pow₀ ha) (by decide))
        d.initial_radius s.startTime_pos.le (sq_nonneg _)))
    exact mul_nonneg (by positivity) (d.fit.pos (Nat.zero_le _)).le
  have hh : Real.exp (Tangent.Radii.phase N A θ j) ≤ A^o*Real.exp
      (Tangent.Radii.phase N A θ 0)*2 := by
    have hu := mul_le_mul_of_nonneg_left (d.fit.brackets (Nat.zero_le _)).2
      (by positivity : 0 ≤ A^o)
    linarith only [(d.fit.brackets hj.le).1,he,hu]
  have he' := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp,Real.log_mul (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow] at he'
  have hn : (2:ℝ) ≤ N := by linarith only [s.large,d.fit.high]
  have hN := zero_lt_one.trans d.fit.positive
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn
  have h₃ : Real.log A ≤ 2*Real.log N := by
    have h₄ := Real.log_le_log hA d.fit.high
    rw [Real.log_mul (by norm_num) hN.ne'] at h₄
    linarith only [h₄,h₂]
  apply Nat.succ_le_succ
  have hx : (j:ℝ) ≤ (2*(o:ℝ)+1)/θ := by
    rw [le_div_iff₀ d.fit.power]
    apply le_of_mul_le_mul_right _ (Real.log_pos d.fit.positive)
    unfold Tangent.Radii.phase at he'
    rw [Nat.cast_zero] at he'
    linarith only [h₂,mul_le_mul_of_nonneg_left d.fit.step_lo (Nat.cast_nonneg (α:=ℝ) j),
      mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) o),he']
  exact_mod_cast hx.trans (Nat.le_ceil _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_time (h : Regime C N θ) (hj : j < endIndex)
    (hl : l ∈ between s N θ j) (ht : s.grid.t (l+1) ≤ A^o*s.grid.t 0)
    (hi : i ≤ j) :
    s.grid.t (level s N θ i + 1) ≤ A^o*s.grid.t 0 ∧
    (d.site (hi.trans hj.le)).S ≤ A^o*s.startTime := by
  have hf := (d.level_le hj.le hi h).trans (Finset.mem_Ico.mp hl).1
  have hk : l+1 ≤ s.grid.k := d.between_lt hj hl
  have hu : s.grid.t (level s N θ i + 1) ≤ s.grid.t (l+1) := by
    clear ht hl
    induction l,hf using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact (ih (Nat.le_of_succ_le hk)).trans (s.grid.step (l+1) hk).1
  refine ⟨hu.trans ht,?_⟩
  have he := (s.scheduled d.fit d.small (hi.trans hj.le)).arc.2.trans
    (s.grid.logPoint_mono (Nat.succ_le_succ hf))
  rw [Mesh.logPoint,min_eq_left hk] at he
  rw [s.grid.start] at ht
  rw [d.site_time]
  exact ((Real.le_sqrt (d.fit.pos (hi.trans hj.le)).le (s.grid.pos _).le).mp
    ((Real.log_le_log_iff (d.fit.pos (hi.trans hj.le)) (Real.sqrt_pos.mpr (s.grid.pos _))).mp he)).trans ht

end Board
end Gauge
end Critical.Shield.Method.Vary

