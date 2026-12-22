import Critical.MeterReading

/-! Uniformity of the local choice variation over the torus. This
bound is for a fixed mesh and is used only for dominated convergence. -/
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

def node (h : s.Room w) (j : ℕ) :=
  m.test s.grid h.symbol ⌊A⌋₊ j (h.stage j)

def output (h : s.Room w) (j : ℕ) (z : ℕ → Ω) :=
  (h.node j).F (restore W z)

theorem output_eq (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) :
    h.output j z =
      (m.rawTest s.grid (decisionMatrix) ⌊A⌋₊ j (h.stage j)).F (restore W z) := by
  rw [output,node,m.test_on_gap _ _ _ _ _ _ (h.gap hj z),sensorRef,h.decision_pick]

end Room

variable (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ

include hj in
theorem layer_pair (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => s.potentialAt j (a n) z) (fun n => s.potentialAt j (b n) z)
      (s.potentialAt j w z) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      Above (decisionMatrix) ((ha n).layer j z) (decisionMatrix) ((hb n).layer j z) τ
        (|θ n| * C) ∧
      Above (decisionMatrix) ((hb n).layer j z) (decisionMatrix) ((ha n).layer j z) τ
        (|θ n| * C) := by
  let L := ‖v‖+1+(‖D‖+1)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L*s.stability j,mul_nonneg hl.le (s.stability_pos _).le,?_⟩
  filter_upwards [ch.bound,cp.bound] with n ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖s.potentialAt j (a n) z - s.potentialAt j (b n) z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  rw [← mul_assoc]
  refine ⟨layer_comparison hj z (ha n) (hb n) hp hq,?_⟩
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  exact layer_comparison hj z (hb n) (ha n) hp hq

include hj in
theorem node_bound (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => s.potentialAt j (a n) z) (fun n => s.potentialAt j (b n) z)
      (s.potentialAt j w z) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : UnitTorus,
      |(ha n).output j z x - (hb n).output j z x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := layer_pair hj z ha hb ch cp
  obtain ⟨L,hL,hS⟩ := switch_exists
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hh := m.pos
  refine ⟨(L/m.H+L/(10*q.setup.δ))*(C*(2*m.H+1+6*(10*q.setup.δ))),by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro x
  rw [(ha n).output_eq hj z,(hb n).output_eq hj z]
  exact (decision_change (d := (ha n).stage j) (e := (hb n).stage j) (z := restore W z)
    (s.grid.pos _) hd (mul_nonneg (abs_nonneg _) hC) ((ha n).decision_gap hj z)
    ((hb n).decision_gap hj z) hn.1 hn.2 (m.probes (Real.sqrt τ)) m.pos hL.le hS (m.width.B*Real.sqrt τ)
    (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ) x).trans_eq (by ring)

include hj in
theorem ray_bound (h : s.Room w) (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => s.potentialAt j (a n) z) (fun n => s.potentialAt j (b n) z)
      (s.potentialAt j w z) D) (r : ℝ) (x : UnitTorus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |(ha n).ray j z r x - (hb n).ray j z r x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := layer_pair hj z ha hb ch cp
  have ht := (local_pair h hj z hb ch.snd cp.snd).1 r x
  refine ⟨C*(|h.ray j z r x|+1),by positivity,?_⟩
  filter_upwards [hc,ht.abs.eventually (gt_mem_nhds (lt_add_one _))] with n hn hh
  have he := VaryMatrix.pair hn.1 hn.2 (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (mul_nonneg (abs_nonneg _) hC) ((ha n).decision_gap hj z) ((hb n).decision_gap hj z) r x
  rw [← mul_assoc]
  exact he.1.trans (mul_le_mul_of_nonneg_left hh.le (by positivity))

end Gauge
end Critical.Shield.Method.Vary
