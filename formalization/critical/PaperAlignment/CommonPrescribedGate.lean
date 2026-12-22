import PaperAlignment.CommonPrescribedNode
import Critical.MeterPath

/-! Differentiate the spatially spread switch and the Gaussian activation. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Plane
open scoped ContinuousMap
def mask (h : Plane s hₐ w) (j : ℕ) (z : Space Ω) := h.allowed.mask hₐ j z
def maskRate (h : Plane s hₐ w) (j : ℕ) (z : Space Ω) (v : Input) (D : UnitTorusOperator) :=
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  let η := m.input W s.grid ⌊A⌋₊ j z
  activateRate η (m.d.spread hr (h.output j z)) (m.d.spread hr (h.outputRate j z v D))

theorem mask_eq (h : Plane s hₐ w) (j : ℕ) (z : Space Ω) :
    h.mask j z = activate (m.input W s.grid ⌊A⌋₊ j z)
      (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) ((h.node j).F z)) := by
  ext x
  exact congrArg (fun t => ψ (t + j₀ (m.input W s.grid ⌊A⌋₊ j z x)))
    (m.d.spread_eq (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.node j) z x).symm


variable (h : Plane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)

include hj in
theorem output_cont (ha : ∀ n, Plane s hₐ (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).phase j z) atTop (𝓝 (h.phase j z)))
    (x : UnitTorus) :
    Tendsto (fun n => (ha n).output j z x) atTop (𝓝 (h.output j z x)) := by
  let r := Real.sqrt (s.grid.t (j+1))
  obtain ⟨hl,hu⟩ := local_pair h hj z ha ht hv
  have hc : Tendsto (fun n => (ha n).vector j z x) atTop (𝓝 (h.vector j z x)) :=
    tendsto_pi_nhds.mpr fun i => hu (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  have he := ((first_smooth m.H).continuous.tendsto _).comp
    ((score_smooth.continuous.tendsto _).comp hc)
  have hf := ((second_smooth (10*q.setup.δ)).continuous.tendsto _).comp
    (hl (m.width.B*r) x)
  exact he.add (((tendsto_const_nhds (x := (1:ℝ))).sub he).mul hf)

include hj in
theorem mask_chord (ha : ∀ n, Plane s hₐ (a n)) (hb : ∀ n, Plane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (hs : h.Clean j z) :
    Chord θ (fun n => (ha n).mask j z) (fun n => (hb n).mask j z)
      (h.mask j z) (h.maskRate j z v D) := by
  obtain ⟨C,_,hc⟩ := node_bound h hj z ha hb ch cp
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => (ha n).node j) (b := fun n => (hb n).node j) (c := h.node j)
    z ch.ne (output_cont h hj z ha ch.fst cp.fst)
    (output_cont h hj z hb ch.snd cp.snd) (output_limit h hj z ha hb ch cp hs) hc
  simp_rw [Plane.mask_eq]
  exact hd.activation (m.input W s.grid ⌊A⌋₊ j z)

#print axioms mask_chord
end Plane
end Critical.Shield.Prescribed
