import PaperAlignment.ShapeChordReading

/-! Uniform bound on all the decision functions and their first variations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

variable (h : (F.pinned r₀).Room w) (hj : j < F.grid.k) (z : ℕ → Ω)
local notation "τ" => F.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open scoped ContinuousMap
include hj in
theorem joint_layer_pair (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      Above (decisionMatrix) ((ha n).layer j z) (decisionMatrix) ((hb n).layer j z) τ
        (|θ n| * C) ∧
      Above (decisionMatrix) ((hb n).layer j z) (decisionMatrix) ((ha n).layer j z) τ
        (|θ n| * C) := by
  let L := ‖v‖+1+(‖D‖+1)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L*F.price j,mul_nonneg hl.le (F.price_pos _).le,?_⟩
  filter_upwards [ch.bound,cp.bound] with n ht₁ ht₂
  have hp : dist (a n) (b n) ≤ |θ n| * L := by
    rw [dist_eq_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (abs_nonneg _))
  have hq : ‖(F.pinned (rₐ n)).potentialAt j (a n) z - (F.pinned (rᵦ n)).potentialAt j (b n) z‖ ≤ |θ n| * L :=
    ht₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  rw [← mul_assoc]
  refine ⟨joint_layer_comparison hj z (ha n) (hb n) hp hq,?_⟩
  rw [dist_comm] at hp
  rw [norm_sub_rev] at hq
  exact joint_layer_comparison hj z (hb n) (ha n) hp hq

include hj in
theorem joint_node_bound (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : UnitTorus,
      |(ha n).output j z x - (hb n).output j z x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := joint_layer_pair hj z ha hb ch cp
  obtain ⟨L,hL,hS⟩ := switch_exists
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hh := m.pos
  refine ⟨(L/m.H+L/(10*q.setup.δ))*(C*(2*m.H+1+6*(10*q.setup.δ))),by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro x
  rw [(ha n).output_eq hj z,(hb n).output_eq hj z]
  exact (decision_change (d := (ha n).stage j) (e := (hb n).stage j) (z := restore W z)
    (F.grid.pos _) hd (mul_nonneg (abs_nonneg _) hC) ((ha n).decision_gap hj z)
    ((hb n).decision_gap hj z) hn.1 hn.2 (m.probes (Real.sqrt τ)) m.pos hL.le hS (m.width.B*Real.sqrt τ)
    (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ) x).trans_eq (by ring)

include hj in
theorem joint_ray_bound (h : (F.pinned r₀).Room w) (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) D) (r : ℝ) (x : UnitTorus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |(ha n).ray j z r x - (hb n).ray j z r x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := joint_layer_pair hj z ha hb ch cp
  have ht := (joint_local_pair h hj z hb ch.snd cp.snd).1 r x
  refine ⟨C*(|h.ray j z r x|+1),by positivity,?_⟩
  filter_upwards [hc,ht.abs.eventually (gt_mem_nhds (lt_add_one _))] with n hn hh
  have he := VaryMatrix.pair hn.1 hn.2 (F.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
    (mul_nonneg (abs_nonneg _) hC) ((ha n).decision_gap hj z) ((hb n).decision_gap hj z) r x
  rw [← mul_assoc]
  exact he.1.trans (mul_le_mul_of_nonneg_left hh.le (by positivity))


include hj in
theorem joint_output_limit (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) D) (hs : h.Clean j z) (x : UnitTorus) :
    Tendsto (fun n => (θ n)⁻¹ • ((ha n).output j z x - (hb n).output j z x)) atTop
      (𝓝 (h.outputRate j z v D x)) := by
  let r := Real.sqrt τ
  let R := m.width.B*r
  have hc : Chord θ (fun n => (ha n).vector j z x) (fun n => (hb n).vector j z x)
      (h.vector j z x) (h.vectorRate j z v D x) :=
    Chord.finite ch.ne fun i => joint_local_chord h hj z ha hb ch cp
      (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  obtain ⟨C,hC,hh⟩ := joint_ray_bound hj z h ha hb ch cp R x
  have ht := hc.map (score_smooth.hasStrictFDerivAt (by simp))
  simp_rw [fun n => (ha n).output_eq hj z,fun n => (hb n).output_eq hj z]
  exact ht.decision_rate ((joint_local_pair h hj z ha ch.fst cp.fst).1 R x)
    ((joint_local_pair h hj z hb ch.snd cp.snd).1 R x) hC hh m.pos
    (mul_pos (by norm_num) q.setup.pos) (hs x)


end ShapeGauges
end Critical.Shield.Method.Vary
end