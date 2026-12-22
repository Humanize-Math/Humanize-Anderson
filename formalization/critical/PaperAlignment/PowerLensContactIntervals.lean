import PaperAlignment.PowerLensContactObserve
import PaperAlignment.PowerLensContactResult
import PaperAlignment.PowerLensMildSides

/-! A common majorant for all possible candidate gaps. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactIntervals : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem contact_range_bound (h : Fit N A θ) (hl : 2/θ ≤ Real.log N) :
    (endIndex : ℝ) ≤ A := by
  refine h.duration.trans (le_trans ?_ h.low)
  have hn := zero_lt_one.trans h.positive
  have hh := Real.log_pos h.positive
  refine (mul_le_mul_of_nonneg_right hl (div_nonneg hn.le hh.le)).trans_eq ?_
  field_simp

theorem contact_rad_mono (h : Fit N A θ) (hg : Regime C N θ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ endIndex) : rad i ≤ rad j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hp := h.pos (Nat.le_of_succ_le hj)
    have hh := (le_div_iff₀ hp).mp ((by norm_num : (1:ℝ) ≤ 16).trans (hg.bounds h hj).1)
    rw [one_mul] at hh
    exact (ih (Nat.le_of_succ_le hj)).trans hh

theorem contact_motion_gap {A Z r R : ℝ} (hA : 256 ≤ A) (hZ : 30 ≤ Z)
    (hr : 0 ≤ r) (hu : r ≤ R/(⌊A⌋₊:ℝ)^Z) :
    A^23*r ≤ R := by
  let n := (⌊A⌋₊:ℝ)
  have hn : 16 ≤ n := by unfold n;linarith only [hA,Nat.lt_floor_add_one A]
  have hn' : 1 ≤ n := by linarith only [hn]
  have ha : 0 < A := by linarith only [hA]
  have hn₀ := zero_lt_one.trans_le hn'
  have hu' : A ≤ 2*n := by unfold n;linarith only [hA,Nat.lt_floor_add_one A]
  have he : A^23 ≤ n^Z := by
    refine le_trans (pow_le_pow_left₀ ha.le hu' 23) ?_
    have hf : n^(30:ℕ) ≤ n^Z := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num;exact hZ)
    refine le_trans ?_ hf
    have hg : (2:ℝ)^23 ≤ n^7 := le_trans (by norm_num : (2:ℝ)^23 ≤ 16^7)
      (pow_le_pow_left₀ (by norm_num) hn 7)
    rw [mul_pow,show (30:ℕ)=7+23 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right hg (pow_nonneg hn₀.le _)
  refine le_trans ?_ ((le_div_iff₀ (by positivity : 0 < n^Z)).mp hu)
  exact (by ring : A^23*r = r*(A^23)).trans_le
    (mul_le_mul_of_nonneg_left he hr)


theorem contact_sum_caps {ν : Measure (ℕ → Ω)} (I : Finset ℕ) {U : ℕ → (ℕ → Ω) → ℂ}
    (h : ∀ i ∈ I, Capped ν 128 (U i) D) :
    ∃ V : (ℕ → Ω) → ℝ, Bound ν 128 V (I.card * D) ∧
      ∀ᵐ z ∂ν, ∀ I' : Finset ℕ, I' ⊆ I → ‖∑ j ∈ I', U j z‖ ≤ V z := by
  unfold Capped at h
  choose! Y hY hm using h
  refine ⟨_,Bound.uniform_sum (T:=Y) (by decide : 128 ≠ 0) I hY,?_⟩
  have h₀' : ∀ᵐ z ∂ν, ∀ i, ∀ _ : i ∈ I, ‖U i z‖ ≤ Y i z :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hm i)
  filter_upwards [h₀'] with z hz I' hi
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun j _ _ => norm_nonneg (U j z))).trans ?_)
  exact Finset.sum_le_sum hz


end Board
end Gauge
end Critical.Shield.Method.Vary
end
