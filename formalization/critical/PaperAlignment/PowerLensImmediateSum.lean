import PaperAlignment.PowerLensContactDepth
import PaperAlignment.CrudeMotions

/-! Exact telescoping in the true sampled channels, including either convention
    at the observation block boundary. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateSumulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}

theorem immediate_sum (hi : i ≤ k) (hk : k ≤ endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ b : PT,
    (∑ j ∈ Finset.Ico i k, d.mildReport e hσ j X b z) =
      Reading.shortJump (obsA) hσ z ((h₀).jointRate (coord (last+1)) (obs) z
        (d.completeNoise hk X z - d.completeNoise (hi.trans hk) X z)) b := by
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr
      (fun hj => d.mild_motion_entry (j:=j) e hσ hj X)),
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun hj => d.completeNoise_increment (j:=j) hj X))]
      with z h₁ h₂ b
  let F (l : ℕ) := if hl : l ≤ endIndex then
    Reading.shortJump (obsA) hσ z ((h₀).jointRate (coord (last+1)) (obs) z
      (d.completeNoise hl X z)) b else 0
  have hh : F k - F i = ∑ j ∈ Finset.Ico i k, d.mildReport e hσ j X b z := by
    rw [← Finset.sum_Ico_sub F hi]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := (Finset.mem_Ico.mp hj).2.trans_le hk
    simp only [F,dif_pos h.le,dif_pos (Nat.succ_le_of_lt h)]
    have hev : d.completeNoise (k:=j+1) h X z - d.completeNoise h.le X z =
        d.annularVelocity h X z := h₂ j h
    rw [mildReport,h₁ j h b,←hev]
    simp only [Reading.shortJump,map_sub,ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]
  rw [←hh]
  simp only [F,dif_pos hk,dif_pos (hi.trans hk),Reading.shortJump,map_sub,
    ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]

variable [HeatRatio]

theorem immediate_index (h : Fit N A θ) (hg : Regime C N θ) (hn : 2 ≤ N)
    (hl : l ≤ k+1) (hk : k ≤ endIndex) (hl' : l ≤ endIndex)
    (hs : rad k ≤ Real.exp y) :
    (∃ i : ℕ, i ≤ l ∧ k-recentDepth θ ≤ i ∧ motionEnd N A θ y l = Finset.Ico i l) ∨
      motionEnd N A θ y l = ∅ := by
  let I := motionEnd N A θ y l
  by_cases hu : I.Nonempty
  · let i := I.min' hu
    have hi : i ∈ motionEnd N A θ y l := I.min'_mem hu
    have hh := motion_end_index h hg hn hl hk hs hi
    have he := Finset.mem_filter.mp hi
    have hil := Finset.mem_range.mp he.1
    refine .inl ⟨i,hil.le,by omega,?_⟩
    ext j
    constructor
    · intro hj
      exact Finset.mem_Ico.mpr ⟨I.min'_le j hj,Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩
    intro hj
    obtain ⟨hij,hjl⟩ := Finset.mem_Ico.mp hj
    have ha := (zero_lt_one.trans h.positive).trans_le h.low
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjl,he.2.trans_le
      (mul_le_mul_of_nonneg_left (contact_rad_mono h hg hij (hjl.le.trans hl')) (by positivity))⟩
  exact .inr (Finset.not_nonempty_iff_eq_empty.mp hu)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
