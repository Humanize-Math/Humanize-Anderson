import Critical.MeterNode
import Critical.MeterSpread
import Critical.MeterActivate

/-! The derivative goes through the actual fuzzy decision, the
smoothing density, the jitter and the final activation switch. -/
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
open scoped ContinuousMap

namespace Room

def mask (h : s.Room w) (j : ℕ) (z : ℕ → Ω) :=
  m.amplitude W s.grid h.symbol ⌊A⌋₊ j (h.stage j) (restore W z)

def maskRate (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator) :=
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  let η := m.input W s.grid ⌊A⌋₊ j (restore W z)
  activateRate η (m.d.spread hr (h.output j z)) (m.d.spread hr (h.outputRate j z v D))

theorem mask_eq (h : s.Room w) (j : ℕ) (z : ℕ → Ω) :
    h.mask j z = activate (m.input W s.grid ⌊A⌋₊ j (restore W z))
      (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) ((h.node j).F (restore W z))) := by
  ext x
  exact congrArg (fun t => ψ (t + j₀ (m.input W s.grid ⌊A⌋₊ j (restore W z) x)))
    (m.d.spread_eq (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.node j) (restore W z) x).symm

end Room

variable (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)

include hj in
theorem output_cont (ha : ∀ n, s.Room (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => s.potentialAt j (a n) z) atTop (𝓝 (s.potentialAt j w z)))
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
  simp_rw [fun n => (ha n).output_eq hj z,h.output_eq hj z]
  exact he.add (((tendsto_const_nhds (x := (1:ℝ))).sub he).mul hf)

include hj in
theorem mask_chord (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => s.potentialAt j (a n) z) (fun n => s.potentialAt j (b n) z)
      (s.potentialAt j w z) D) (hs : h.Clean j z) :
    Chord θ (fun n => (ha n).mask j z) (fun n => (hb n).mask j z)
      (h.mask j z) (h.maskRate j z v D) := by
  obtain ⟨C,_,hc⟩ := node_bound hj z ha hb ch cp
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => (ha n).node j) (b := fun n => (hb n).node j) (c := h.node j)
    (restore W z) ch.ne (output_cont h hj z ha ch.fst cp.fst)
    (output_cont h hj z hb ch.snd cp.snd) (output_limit h hj z ha hb ch cp hs) hc
  simp_rw [Room.mask_eq]
  exact hd.activation (m.input W s.grid ⌊A⌋₊ j (restore W z))

end Gauge
end Critical.Shield.Method.Vary
