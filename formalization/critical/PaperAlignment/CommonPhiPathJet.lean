import PaperAlignment.CommonPhiRestore
import PaperAlignment.CommonPhiPathInput
import PaperAlignment.CommonPhiPathGrowth
import PaperAlignment.CommonPhiPathMotion

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPathJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Gauge Gauge.Shot Gauge.Room

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ

namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
open scoped ContinuousMap
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The deterministic gain applies even when the path has left the good
set. The resulting majorant lives on the original sequence space. -/
theorem restored_dominates (hw : -w.1 < A+2) (hj : j ≤ s.grid.k) (v : Input) :
    ∃ f : (ℕ → Ω) → ℝ, MemLp f 128 ν₀ ∧ ∀ z, ‖h.jet j v s.surface (restore W z)‖ ≤ f z := by
  have hi : MemLp (h.toPosition.initialJet v s.surface ∘ restore W) 128 ν₀ := by
    simpa using h.toPosition.restored_jet_moment hw (n:=128) (by decide) v
  refine ⟨fun z => (1+fixedGain m)^j *
    (‖v‖ * s.reserve + ‖h.toPosition.initialJet v s.surface (restore W z)‖),
    ((memLp_const (‖v‖ * s.reserve)).add hi.norm).const_mul _,?_⟩
  exact fun z => h.global_jet hj (restore W z) v

theorem inverse_dominates (hw : -w.1 < A+2) (hj : j ≤ s.grid.k)
    {r : ℝ} (hs : -r ∈ s.grid.arc j) (v : Input) (b : State) :
    let y := (h.allowed.phiView hₐ hj hs).onSource W
    ∃ f : (ℕ → Ω) → ℝ, MemLp f 128 ν₀ ∧ ∀ z,
      ‖y.motion z b (h.jet j v s.surface (restore W z))‖ ≤ f z := by
  intro y
  obtain ⟨g,hg,hb⟩ := h.restored_dominates hw hj v
  exact y.motion_dominated b (fun z => h.allowed.phiBounded hₐ hj (restore W z)) hg hb

end PhiPlane
end Critical.Shield.Prescribed
