import Critical.AnnulusFrozenLayer
import Critical.OriginMaskDecay
import Critical.TransitEndPrism

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot

variable (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

/-- The measured Green operator has the physical kinetic symbol even though
the masks are drawn from the frozen decision matrix. -/
def frozenFace (h : s.Room w) {j : ℕ} (hj : j < s.grid.k) :=
  h.frozenContact hj.le (s.grid.arc_right j)

local notation "c₀" => h.frozenFace hj

theorem frozen_time : (c₀).S = s.grid.t (j+1) := by
  change RealAxis.HeatSymbol.time (-s.grid.logPoint (j+1)) = _
  rw [Mesh.logPoint_time,min_eq_left hj]

def frozenInserted (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2) :=
  (c₀).base^2*(⟪sandwich (c₀) z v.2.1 D f,f⟫_ℂ).re/s.grid.t (j+1)

theorem frozen_decay (hj : j < s.grid.k) (z : ℕ → Ω) {σ : ℝ} (hs : 0 < σ)
    (ht : s.grid.t j ≤ σ^2) :
    Decay.Prepared ((h.frozenStage j).V (restore W z)) σ heatCost := by
  let v := restore W z
  let play (l : ℕ) := m.startAt h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix)
    s.rolling_good.2.1.1 l l
  have hh (l : ℕ) : (play l).V (h.deck l v) = (h.frozenStage l).V v := by
    cases l with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix)
        s.rolling_good.2.1.1 (k+1) v k (Nat.le_succ k) (fun _ => true)
  intro ψ k g hg
  rw [← hh j]
  exact Alarm.tape_cost h.data.i m s.grid B h.data.c h.data.kinetic (decisionMatrix)
    s.rolling_good.2.1.1 j s.width s.rolling_good j hj hs ht (h.deck j v) g hg

end Room

end Gauge
end Critical.Shield.Method.Vary
