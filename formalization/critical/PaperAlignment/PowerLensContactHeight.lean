import PaperAlignment.PowerLensContactGate
import PaperAlignment.PowerLensSwitchMajor

/-! Exact old boundary norm, at the whole-law height of the current block. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactHeight : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open scoped ENNReal
variable {D γ : ℝ} {a v o i : ℕ}

theorem contact_peak_finite (hp : d.ShortPointOrders hσ X 128 D) (hi : i ≤ endIndex) :
    d.mildFullPeak hσ hi X ≠ ⊤ := by
  let e := s.scheduled d.fit d.small hi
  refine ne_of_lt (lt_of_le_of_lt (b:=ENNReal.ofReal D) ?_ ENNReal.ofReal_lt_top)
  refine iSup_le fun p => ?_
  simpa only [Nat.cast_ofNat] using (order_256 ((hp hi e.bound e.arc).2 p) |>.limit
    (by decide : 128 ≤ 256)).upper

private theorem contact_sup_insert {n i : ℕ} (R : ℕ → ℝ)
    (F : ∀ i : ℕ, i ≤ n → ℝ) (D : ℝ) (hi : i ≤ n) :
    D + R i * F i hi ≤
      D + (Finset.range (n+1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        (fun j => R j * F (min j n) (min_le_right j n)) := by
  refine add_le_add le_rfl ?_
  have h := Finset.le_sup' (fun j => R j * F (min j n) (min_le_right j n))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have he (j) (hj : j ≤ n) (e : j = i) : F j hj = F i hi := by subst j; rfl
  change R i * F (min i n) (min_le_right i n) ≤ _ at h
  rw [he _ _ (min_eq_left hi)] at h
  exact h

theorem contact_current_height (hi : i ≤ endIndex) (X : TangentV) (D : ℝ) :
    D + (rad i / (r₀))^(1/4:ℝ) * (d.mildFullPeak hσ hi X).toReal ≤
      d.mildFullHeight hσ X D := by
  exact contact_sup_insert (fun j => (rad j / (r₀))^(1/4:ℝ))
    (fun _ hj => (d.mildFullPeak hσ hj X).toReal) D hi

theorem contact_adjust (hk : k ≤ endIndex) (hi : i ≤ endIndex)
    (hD : 0 ≤ D) (hy : rad k ≤ A^a*rad i) :
    (d.mildFullPeak hσ hi X).toReal ≤ A^a*d.mildFullMajor hσ X D k := by
  have hr := d.fit.pos (Nat.zero_le (endIndex))
  have hi' := d.fit.pos hi
  have hk' := d.fit.pos hk
  have hA := s.pos
  have hu : 1 ≤ A^a := one_le_pow₀ (by linarith only [s.large])
  have he : 0 ≤ d.mildFullHeight hσ X D :=
    (add_nonneg hD (mul_nonneg (Real.rpow_nonneg
      (div_nonneg hi'.le hr.le) _) ENNReal.toReal_nonneg)).trans (d.contact_current_height hσ hi X D)
  refine le_trans (b:=((r₀) / rad i)^(1/4:ℝ) * d.mildFullHeight hσ X D) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left hD).trans (d.contact_current_height hσ hi X D)) (by positivity))
    rw [←mul_assoc,←Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀ hi'.ne',div_self hr.ne',Real.one_rpow,one_mul]
  · unfold mildFullMajor
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ he
    have hh : (r₀)/rad i ≤ A^a*((r₀)/rad k) := by
      rw [←mul_div_assoc,div_le_div_iff₀ hi' hk']
      linarith only [mul_le_mul_of_nonneg_left hy hr.le]
    refine (Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hu
      (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
