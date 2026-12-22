import PaperAlignment.CommonPrescribedNodeBound
import Critical.MeterPath

/-! Differentiate away from simultaneous switch failures. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedNodeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def vector (h : Plane s hₐ w) (j : ℕ) (z : Space Ω) (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => h.value j z (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)

def vectorRate (h : Plane s hₐ w) (j : ℕ) (z : Space Ω) (v : Input) (D : UnitTorusOperator)
    (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => h.slope j z v D (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)

def Clean (h : Plane s hₐ w) (j : ℕ) (z : Space Ω) : Prop :=
  ∀ x : UnitTorus, 6*(10*q.setup.δ) ≤ h.ray j z (m.width.B*Real.sqrt (s.grid.t (j+1))) x ∨
    2*m.H ≤ score (h.vector j z x)

def outputRate (h : Plane s hₐ w) (j : ℕ) (z : Space Ω) (v : Input) (D : UnitTorusOperator)
    (x : UnitTorus) :=
  fderiv ℝ (first m.H) (score (h.vector j z x))
    (fderiv ℝ score (h.vector j z x) (h.vectorRate j z v D x))


variable (h : Plane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
local notation "τ" => s.grid.t (j+1)

include hj in
theorem output_limit (ha : ∀ n, Plane s hₐ (a n)) (hb : ∀ n, Plane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) D) (hs : h.Clean j z) (x : UnitTorus) :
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
  exact ht.decision_rate ((local_pair h hj z ha ch.fst cp.fst).1 R x)
    ((local_pair h hj z hb ch.snd cp.snd).1 R x) hC hh m.pos
    (mul_pos (by norm_num) q.setup.pos) (hs x)

#print axioms output_limit
end Plane
end Critical.Shield.Prescribed
