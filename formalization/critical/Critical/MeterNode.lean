import Critical.MeterDecision
import Critical.MeterNodeCost

/-! The derivative of the score switch at a safe physical sample.
At the boundary of the Rayleigh cutoff we still need no derivative
of the infimum. -/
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

namespace Room

def vector (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => h.value j z (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)

def vectorRate (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)
    (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => h.slope j z v D (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)

def Clean (h : s.Room w) (j : ℕ) (z : ℕ → Ω) : Prop :=
  ∀ x : UnitTorus, 6*(10*q.setup.δ) ≤ h.ray j z (m.width.B*Real.sqrt (s.grid.t (j+1))) x ∨
    2*m.H ≤ score (h.vector j z x)

def outputRate (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)
    (x : UnitTorus) :=
  fderiv ℝ (first m.H) (score (h.vector j z x))
    (fderiv ℝ score (h.vector j z x) (h.vectorRate j z v D x))

end Room

variable (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)

include hj in
theorem output_limit (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => s.potentialAt j (a n) z) (fun n => s.potentialAt j (b n) z)
      (s.potentialAt j w z) D) (hs : h.Clean j z) (x : UnitTorus) :
    Tendsto (fun n => (θ n)⁻¹ • ((ha n).output j z x - (hb n).output j z x)) atTop
      (𝓝 (h.outputRate j z v D x)) := by
  let r := Real.sqrt τ
  let R := m.width.B*r
  have hc : Chord θ (fun n => (ha n).vector j z x) (fun n => (hb n).vector j z x)
      (h.vector j z x) (h.vectorRate j z v D x) :=
    Chord.finite ch.ne fun i => local_chord h hj z ha hb ch cp
      (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
  obtain ⟨C,hC,hh⟩ := ray_bound hj z h ha hb ch cp R x
  have ht := hc.map (score_smooth.hasStrictFDerivAt (by simp))
  simp_rw [fun n => (ha n).output_eq hj z,fun n => (hb n).output_eq hj z]
  exact ht.decision_rate ((local_pair h hj z ha ch.fst cp.fst).1 R x)
    ((local_pair h hj z hb ch.snd cp.snd).1 R x) hC hh m.pos
    (mul_pos (by norm_num) q.setup.pos) (hs x)

end Gauge
end Critical.Shield.Method.Vary
