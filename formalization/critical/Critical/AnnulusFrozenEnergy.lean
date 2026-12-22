import Critical.AnnulusFrozenLayer
import Critical.AnnulusFrozenRelative

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenEnergyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open VaryMatrix
variable {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)


def frozenV (j : ℕ) (z : ℕ → Ω) := (h.frozenStage j).V (restore W z)

theorem frozen_pick : Frozen.pick (hd₀) q.setup.small h.symbol = (decisionMatrix) :=
  Frozen.pinned _ _ (Frozen.close_matrix h.cube (hd₀) h.frozen_range)

include hj in
theorem frozen_comparison (h : s.Room w) (g : s.Room u) {ε : ℝ} (hd : dist w u ≤ ε)
    (hv : ‖h.frozenV j z - g.frozenV j z‖ ≤ ε) :
    Above (decisionMatrix) (h.frozenLayer j z) (decisionMatrix) (g.frozenLayer j z)
      τ (ε*s.stability j) := by
  have hh := Frozen.compare_fixed (b := h.frozenStage j) (c := g.frozenStage j) (z := restore W z)
    (hd₀) q.setup.small (s.grid.pos _) h.cube g.cube
    (h.frozen_stage_principal j) (g.frozen_stage_principal j) (g.frozen_gap hj z)
    (dist_nonneg.trans hd) (fun i k => (h.matrix_dist g i k).trans hd)
    (h.frozen_pick.trans g.frozen_pick.symm) hv (g.frozen_bounded hj.le _)
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl,h.frozen_pick,
    show matrixHeat g.data.G g.cube = g.symbol from rfl,g.frozen_pick] at hh
  exact hh

include hj in
theorem frozen_approximates (ha : ∀ n, s.Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).frozenV j z) atTop (𝓝 (h.frozenV j z))) :
    Local.Approximates (decisionMatrix) (h.frozenLayer j z) (fun _ => (decisionMatrix))
      (fun n => (ha n).frozenLayer j z) τ := by
  intro ε he
  let C := s.stability j
  have hc : 0 < C := s.stability_pos _
  have hp : 0 < ε/C := div_pos he hc
  filter_upwards [Metric.tendsto_nhds.mp ht _ hp,
    (tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually (gt_mem_nhds hp)] with n hn hm
  have h₁ := frozen_comparison hj z (ha n) h hn.le hm.le
  rw [dist_comm] at hn
  rw [norm_sub_rev] at hm
  have h₂ := frozen_comparison hj z h (ha n) hn.le hm.le
  rw [div_mul_cancel₀ _ hc.ne'] at h₁ h₂
  exact ⟨h₂,h₁⟩

include hj in
theorem frozen_rates (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ f, |Local.rate (decisionMatrix)
      ((ha n).frozenLayer j z) (decisionMatrix) ((hb n).frozenLayer j z) τ (θ n) f| ≤
        K * Local.energy (decisionMatrix) (h.frozenLayer j z) τ f := by
  let L := ‖v‖+1+(‖D‖+1)
  let C := L*s.stability j
  have hl : 0 < L := by unfold L; positivity
  have hc : 0 ≤ C := mul_nonneg hl.le (s.stability_pos _).le
  refine ⟨2*C,by positivity,?_⟩
  have hx := frozen_approximates h hj z ha ch.fst cp.fst 1 zero_lt_one
  have hy := frozen_approximates h hj z hb ch.snd cp.snd 1 zero_lt_one
  filter_upwards [hx,hy,ch.ne,ch.bound,cp.bound] with n hn hm ht ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖(ha n).frozenV j z - (hb n).frozenV j z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  have h₁ := frozen_comparison hj z (ha n) (hb n) hp hq
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  have h₂ := frozen_comparison hj z (hb n) (ha n) hp hq
  intro f
  rw [Local.rate,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
  have he : 0 ≤ |θ n| * L * s.stability j :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hl.le) (s.stability_pos _).le
  unfold Local.energy C
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁ f,mul_le_mul_of_nonneg_left (hm.2 f) he],
    by linarith only [h₂ f,mul_le_mul_of_nonneg_left (hn.2 f) he]⟩


include hj in
theorem frozen_pair (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      Above (decisionMatrix) ((ha n).frozenLayer j z) (decisionMatrix) ((hb n).frozenLayer j z) τ
        (|θ n| * C) ∧
      Above (decisionMatrix) ((hb n).frozenLayer j z) (decisionMatrix) ((ha n).frozenLayer j z) τ
        (|θ n| * C) := by
  let L := ‖v‖+1+(‖D‖+1)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L*s.stability j,mul_nonneg hl.le (s.stability_pos _).le,?_⟩
  filter_upwards [ch.bound,cp.bound] with n ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖(ha n).frozenV j z - (hb n).frozenV j z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  rw [← mul_assoc]
  refine ⟨frozen_comparison hj z (ha n) (hb n) hp hq,?_⟩
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  exact frozen_comparison hj z (hb n) (ha n) hp hq

end Gauge.Room
end Critical.Shield.Method.Vary

