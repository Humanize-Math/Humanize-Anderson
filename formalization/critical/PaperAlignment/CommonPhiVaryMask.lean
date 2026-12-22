import PaperAlignment.CommonPhiVaryDecision

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
  {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)

open scoped ContinuousMap
include hj hm in
theorem moving_output_cont (ha : ∀ n, PhiPlane s (hH n) (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).phase j z) atTop (𝓝 (h.phase j z)))
    (x : UnitTorus) :
    Tendsto (fun n => (ha n).output j z x) atTop (𝓝 (h.output j z x)) := by
  let r := Real.sqrt (s.grid.t (j+1))
  obtain ⟨hl,hu⟩ := moving_local_pair h hj z hm ha ht hv
  have hc : Tendsto (fun n => (ha n).vector j z x) atTop (𝓝 (h.vector j z x)) :=
    tendsto_pi_nhds.mpr fun i => hu (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  have he := ((first_smooth m.H).continuous.tendsto _).comp
    ((score_smooth.continuous.tendsto _).comp hc)
  have hf := ((second_smooth (10*q.setup.δ)).continuous.tendsto _).comp
    (hl (m.width.B*r) x)
  exact he.add (((tendsto_const_nhds (x := (1:ℝ))).sub he).mul hf)

include hj hm in
theorem moving_mask_chord (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (hs : h.Clean j z) :
    Chord θ (fun n => (ha n).mask j z) (fun n => (hb n).mask j z)
      (h.mask j z) (h.maskRate j z v D) := by
  obtain ⟨C,_,hc⟩ := moving_node_bound h hj z ha hb ch cp
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => (ha n).node j) (b := fun n => (hb n).node j) (c := h.node j)
    z ch.ne (moving_output_cont h hj z hm ha ch.fst cp.fst)
    (moving_output_cont h hj z hm hb ch.snd cp.snd) (moving_output_limit h hj z hm ha hb ch cp hs) hc
  simp_rw [PhiPlane.mask_eq]
  exact hd.activation (m.input W s.grid ⌊A⌋₊ j z)

end PhiPlane
end Critical.Shield.Prescribed
