import PaperAlignment.ShapeChordDecision

/-! Pass the secant through the spread and activation factors. -/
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
theorem joint_output_cont (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) atTop (𝓝 ((F.pinned r₀).potentialAt j w z)))
    (x : UnitTorus) :
    Tendsto (fun n => (ha n).output j z x) atTop (𝓝 (h.output j z x)) := by
  let r := Real.sqrt (F.grid.t (j+1))
  obtain ⟨hl,hu⟩ := joint_local_pair h hj z ha ht hv
  have hc : Tendsto (fun n => (ha n).vector j z x) atTop (𝓝 (h.vector j z x)) :=
    tendsto_pi_nhds.mpr fun i => hu (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  have he := ((first_smooth m.H).continuous.tendsto _).comp
    ((score_smooth.continuous.tendsto _).comp hc)
  have hf := ((second_smooth (10*q.setup.δ)).continuous.tendsto _).comp
    (hl (m.width.B*r) x)
  simp_rw [fun n => (ha n).output_eq hj z,h.output_eq hj z]
  exact he.add (((tendsto_const_nhds (x := (1:ℝ))).sub he).mul hf)

include hj in
theorem joint_mask_chord (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) D) (hs : h.Clean j z) :
    Chord θ (fun n => (ha n).mask j z) (fun n => (hb n).mask j z)
      (h.mask j z) (h.maskRate j z v D) := by
  obtain ⟨C,_,hc⟩ := joint_node_bound hj z ha hb ch cp
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (F.grid.pos (j+1)))
    (a := fun n => (ha n).node j) (b := fun n => (hb n).node j) (c := h.node j)
    (restore W z) ch.ne (joint_output_cont h hj z ha ch.fst cp.fst)
    (joint_output_cont h hj z hb ch.snd cp.snd) (joint_output_limit h hj z ha hb ch cp hs) hc
  simp_rw [Room.mask_eq]
  exact hd.activation (m.input W F.grid ⌊A⌋₊ j (restore W z))


end ShapeGauges
end Critical.Shield.Method.Vary
end