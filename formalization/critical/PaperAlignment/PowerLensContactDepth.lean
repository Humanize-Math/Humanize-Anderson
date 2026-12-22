import PaperAlignment.PowerLensContactPrefix

/-! The remaining list has bounded length, uniformly in the microscopic scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactDepth : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall
variable [HeatRatio]
variable {r D γ : ℝ} {a v o : ℕ}


variable {G κ : ℝ} {E : Set (ℕ → Ω)}




def recentDepth (θ : ℝ) : ℕ := ⌈92/θ⌉₊

theorem motion_end_step (h : Fit N A θ) (hg : Regime C N θ) (hn : 2 ≤ N)
    (hj : j < endIndex) :
    A^(θ/4) * rad j ≤ rad (j+1) := by
  have hn' := zero_lt_one.trans h.positive
  have ha := hn'.trans_le h.low
  have hm := Real.rpow_nonneg hn'.le (θ/2)
  have he : N^θ = N^(θ/2)*N^(θ/2) := by
    rw [←Real.rpow_add hn',add_halves]
  have hb : 2 ≤ N^(θ/2) := by
    have hh := hg.low
    rw [he] at hh
    nlinarith only [hm,hh]
  refine (le_div_iff₀ (h.pos hj.le)).mp (le_trans ?_ (h.ratio hj).1)
  have hu : A ≤ N^(2:ℝ) := by
    rw [Real.rpow_two]
    exact h.high.trans ((mul_le_mul_of_nonneg_right hn hn'.le).trans_eq (sq N).symm)
  refine (Real.rpow_le_rpow ha.le hu (by linarith only [h.power] : 0 ≤ θ/4)).trans ?_
  rw [←Real.rpow_mul hn'.le,show 2*(θ/4) = θ/2 by ring,he]
  linarith only [mul_le_mul_of_nonneg_right hb hm]

theorem motion_end_growth (h : Fit N A θ) (hg : Regime C N θ) (hn : 2 ≤ N)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ endIndex) :
    (A^(θ/4))^(j-i) * rad i ≤ rad j := by
  have ha := (zero_lt_one.trans h.positive).trans_le h.low
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Nat.succ_sub hij,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (by positivity)).trans
      (motion_end_step h hg hn hj)

theorem motion_end_index (h : Fit N A θ) (hg : Regime C N θ) (hn : 2 ≤ N)
    {l : ℕ} (hl : l ≤ k+1) (hk : k ≤ endIndex) (hs : rad k ≤ Real.exp y)
    (hj : j ∈ motionEnd N A θ y l) :
    k-j < recentDepth θ := by
  obtain ⟨hj,hr⟩ := Finset.mem_filter.mp hj
  have hjk : j ≤ k := Nat.le_of_lt_succ ((Finset.mem_range.mp hj).trans_le hl)
  have ha := h.positive.trans_le h.low
  have ha' := zero_lt_one.trans ha
  by_contra! hle
  have hh : 92/θ ≤ ((k-j:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
  have he : A^23 ≤ (A^(θ/4))^(k-j) := by
    rw [←Real.rpow_mul_natCast ha'.le]
    rw [←Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le ha.le ?_
    have ht := (div_le_iff₀ h.power).mp hh
    push_cast
    linarith only [ht]
  exact (not_le_of_gt hr)
    ((mul_le_mul_of_nonneg_right he (h.pos (hjk.trans hk)).le).trans
      ((motion_end_growth h hg hn hjk hk).trans hs))

theorem motion_end_length (h : Fit N A θ) (hg : Regime C N θ) (hn : 2 ≤ N)
    {l : ℕ} (hl : l ≤ k+1) (hk : k ≤ endIndex) (hs : rad k ≤ Real.exp y) :
    (motionEnd N A θ y l).card ≤ recentDepth θ := by
  have he : motionEnd N A θ y l ⊆ Finset.Ico ((k+1)-recentDepth θ) (k+1) := by
    intro j hj
    have hb := motion_end_index h hg hn hl hk hs hj
    exact Finset.mem_Ico.mpr ⟨by omega,(Finset.mem_range.mp (Finset.mem_filter.mp hj).1).trans_le hl⟩
  refine (Finset.card_le_card he).trans ?_
  rw [Nat.card_Ico]
  omega


end Board
end Gauge
end Critical.Shield.Method.Vary
end
