import Critical.MeterChord
import Critical.MeterTrack
import Critical.AnnulusFrozenRoom
import Critical.AnnulusFrozenRelative

/-! The two actual moving operators satisfy the relative energy
estimates for the variational derivative. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix
namespace Gauge
variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

namespace Room
variable (h : s.Room w)

def symbol := matrixHeat h.data.G h.cube

def layer (j : ℕ) (z : ℕ → Ω) := (h.stage j).A (restore W z)

theorem gap (hj : j < s.grid.k) (z : ℕ → Ω) :
    Screen.Lower h.symbol (Screen.form (h.layer j z)) (s.grid.t (j+1)) (10*q.setup.δ) :=
  (h.stages hj (restore W z) j (Nat.lt_succ_self _)).2

theorem decision_pick : Frozen.pick (hd₀) q.setup.small h.symbol = (decisionMatrix) :=
  Frozen.pinned _ _ (Frozen.close_matrix h.cube (hd₀) h.frozen_range)

theorem stage_eq (hj : j ≤ s.grid.k) : h.stage j = h.frozenStage j :=
  h.frozen_identical hj

theorem decision_gap (hj : j < s.grid.k) (z : ℕ → Ω) :
    Screen.Lower (decisionMatrix) (Screen.form (h.layer j z)) (s.grid.t (j+1)) (10*q.setup.δ) := by
  rw [layer,h.stage_eq hj.le]
  exact h.frozen_sensor hj (restore W z)

end Room
variable (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ

def stability (s : Gauge W φ m B A) (j : ℕ) :=
  VaryMatrix.budget (s.grid.t (j+1)) (10*q.setup.δ) (q.setup.potential/s.startTime)

theorem stability_pos (s : Gauge W φ m B A) (j : ℕ) : 0 < s.stability j := by
  have hp := q.setup.bound
  have hd := q.setup.pos
  have ht := s.grid.pos (j+1)
  have hn := s.startTime_pos
  unfold stability VaryMatrix.budget
  positivity

include hj in
theorem layer_comparison (h : s.Room w) (g : s.Room u) {ε : ℝ} (hd : dist w u ≤ ε)
    (hv : ‖s.potentialAt j w z - s.potentialAt j u z‖ ≤ ε) :
    Above (decisionMatrix) (h.layer j z) (decisionMatrix) (g.layer j z) τ (ε*s.stability j) := by
  rw [h.potential,g.potential] at hv
  have hh := Frozen.compare_fixed (b := h.stage j) (c := g.stage j) (z := restore W z)
    (hd₀) q.setup.small (s.grid.pos _) h.cube g.cube
    (h.kinetic_stage j) (g.kinetic_stage j) (g.gap hj z)
    (dist_nonneg.trans hd) (fun i k => (h.matrix_dist g i k).trans hd)
    (h.decision_pick.trans g.decision_pick.symm) hv (g.bounded hj.le _)
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl,h.decision_pick,
    show matrixHeat g.data.G g.cube = g.symbol from rfl,g.decision_pick] at hh
  exact hh

include hj in
theorem layer_approximates (ha : ∀ n, s.Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => s.potentialAt j (a n) z) atTop (𝓝 (s.potentialAt j w z))) :
    Local.Approximates (decisionMatrix) (h.layer j z) (fun _ => (decisionMatrix))
      (fun n => (ha n).layer j z) τ := by
  intro ε he
  let C := s.stability j
  have hc : 0 < C := s.stability_pos _
  have hp : 0 < ε/C := div_pos he hc
  filter_upwards [Metric.tendsto_nhds.mp ht _ hp,
    (tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually (gt_mem_nhds hp)] with n hn hm
  have h₁ := layer_comparison hj z (ha n) h hn.le hm.le
  rw [dist_comm] at hn
  rw [norm_sub_rev] at hm
  have h₂ := layer_comparison hj z h (ha n) hn.le hm.le
  rw [div_mul_cancel₀ _ hc.ne'] at h₁ h₂
  exact ⟨h₂,h₁⟩

include hj in
theorem layer_rates (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => s.potentialAt j (a n) z) (fun n => s.potentialAt j (b n) z)
      (s.potentialAt j w z) D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ f, |Local.rate (decisionMatrix)
      ((ha n).layer j z) (decisionMatrix) ((hb n).layer j z) τ (θ n) f| ≤
        K * Local.energy (decisionMatrix) (h.layer j z) τ f := by
  let L := ‖v‖+1+(‖D‖+1)
  let C := L*s.stability j
  have hl : 0 < L := by unfold L; positivity
  have hc : 0 ≤ C := mul_nonneg hl.le (s.stability_pos _).le
  refine ⟨2*C,by positivity,?_⟩
  have hx := layer_approximates h hj z ha ch.fst cp.fst 1 zero_lt_one
  have hy := layer_approximates h hj z hb ch.snd cp.snd 1 zero_lt_one
  filter_upwards [hx,hy,ch.ne,ch.bound,cp.bound] with n hn hm ht ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖s.potentialAt j (a n) z - s.potentialAt j (b n) z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  have h₁ := layer_comparison hj z (ha n) (hb n) hp hq
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  have h₂ := layer_comparison hj z (hb n) (ha n) hp hq
  intro f
  rw [Local.rate,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
  have he : 0 ≤ |θ n| * L * s.stability j :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hl.le) (s.stability_pos _).le
  unfold Local.energy C
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁ f,mul_le_mul_of_nonneg_left (hm.2 f) he],
    by linarith only [h₂ f,mul_le_mul_of_nonneg_left (hn.2 f) he]⟩

end Gauge
end Critical.Shield.Method.Vary
