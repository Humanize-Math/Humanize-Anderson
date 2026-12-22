import Critical.AnnulusFrozenReading
import Critical.AnnulusFrozenRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenDerivativeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def FrozenClean (j : ℕ) (z : ℕ → Ω) : Prop :=
  ∀ x : UnitTorus, 6*(δ₀) ≤ h.frozenRay j z (m.width.B*Real.sqrt (s.grid.t (j+1))) x ∨
    2*m.H ≤ score (h.frozenVector j z x)

include hj in
theorem frozen_node_bound (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : UnitTorus,
      |(ha n).frozenOutput j z x - (hb n).frozenOutput j z x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := frozen_pair h hj z ha hb ch cp
  obtain ⟨L,hL,hS⟩ := switch_exists
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hh := m.pos
  refine ⟨(L/m.H+L/(10*q.setup.δ))*(C*(2*m.H+1+6*(10*q.setup.δ))),by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro x
  exact (decision_change (d := (ha n).frozenStage j) (e := (hb n).frozenStage j) (z := restore W z)
    (s.grid.pos _) hd (mul_nonneg (abs_nonneg _) hC) ((ha n).frozen_sensor hj (restore W z))
    ((hb n).frozen_sensor hj (restore W z)) hn.1 hn.2 (m.probes (Real.sqrt τ)) m.pos hL.le hS (m.width.B*Real.sqrt τ)
    (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ) x).trans_eq (by ring)

include hj in
theorem frozen_ray_bound (h : s.Room w) (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) D) (r : ℝ) (x : UnitTorus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |(ha n).frozenRay j z r x - (hb n).frozenRay j z r x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := frozen_pair h hj z ha hb ch cp
  have ht := (frozen_local_pair h hj z hb ch.snd cp.snd).1 r x
  refine ⟨C*(|h.frozenRay j z r x|+1),by positivity,?_⟩
  filter_upwards [hc,ht.abs.eventually (gt_mem_nhds (lt_add_one _))] with n hn hh
  have he := VaryMatrix.pair hn.1 hn.2 (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (mul_nonneg (abs_nonneg _) hC) ((ha n).frozen_sensor hj (restore W z)) ((hb n).frozen_sensor hj (restore W z)) r x
  rw [← mul_assoc]
  exact he.1.trans (mul_le_mul_of_nonneg_left hh.le (by positivity))


include hj in
theorem frozen_output_limit (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) D) (hs : h.FrozenClean j z) (x : UnitTorus) :
    Tendsto (fun n => (θ n)⁻¹ • ((ha n).frozenOutput j z x - (hb n).frozenOutput j z x)) atTop
      (𝓝 (h.frozenOutputRate j z v D x)) := by
  let r := Real.sqrt τ
  let R := m.width.B*r
  have hc : Chord θ (fun n => (ha n).frozenVector j z x) (fun n => (hb n).frozenVector j z x)
      (h.frozenVector j z x) (h.frozenVectorRate j z v D x) :=
    Chord.finite ch.ne fun i => frozen_local_chord h hj z ha hb ch cp
      (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  obtain ⟨C,hC,hh⟩ := frozen_ray_bound hj z h ha hb ch cp R x
  have ht := hc.map (score_smooth.hasStrictFDerivAt (by simp))
  exact ht.decision_rate ((frozen_local_pair h hj z ha ch.fst cp.fst).1 R x)
    ((frozen_local_pair h hj z hb ch.snd cp.snd).1 R x) hC hh m.pos
    (mul_pos (by norm_num) q.setup.pos) (hs x)


include hj in
theorem frozen_output_cont (ha : ∀ n, s.Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).frozenV j z) atTop (𝓝 (h.frozenV j z)))
    (x : UnitTorus) :
    Tendsto (fun n => (ha n).frozenOutput j z x) atTop (𝓝 (h.frozenOutput j z x)) := by
  let r := Real.sqrt (s.grid.t (j+1))
  obtain ⟨hl,hu⟩ := frozen_local_pair h hj z ha ht hv
  have hc : Tendsto (fun n => (ha n).frozenVector j z x) atTop (𝓝 (h.frozenVector j z x)) :=
    tendsto_pi_nhds.mpr fun i => hu (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  have he := ((first_smooth m.H).continuous.tendsto _).comp
    ((score_smooth.continuous.tendsto _).comp hc)
  have hf := ((second_smooth (10*q.setup.δ)).continuous.tendsto _).comp
    (hl (m.width.B*r) x)
  exact he.add (((tendsto_const_nhds (x := (1:ℝ))).sub he).mul hf)

include hj in
theorem frozen_mask_chord (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) D) (hs : h.FrozenClean j z) :
    Chord θ (fun n => (ha n).frozenMask j z) (fun n => (hb n).frozenMask j z)
      (h.frozenMask j z) (h.frozenRate j z v D) := by
  obtain ⟨C,_,hc⟩ := frozen_node_bound h hj z ha hb ch cp
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => (ha n).frozenNode j) (b := fun n => (hb n).frozenNode j) (c := h.frozenNode j)
    (restore W z) ch.ne (frozen_output_cont h hj z ha ch.fst cp.fst)
    (frozen_output_cont h hj z hb ch.snd cp.snd) (frozen_output_limit h hj z ha hb ch cp hs) hc
  simp_rw [Room.frozenMask_eq]
  exact hd.activation (m.input W s.grid ⌊A⌋₊ j (restore W z))

end Gauge.Room
end Critical.Shield.Method.Vary

