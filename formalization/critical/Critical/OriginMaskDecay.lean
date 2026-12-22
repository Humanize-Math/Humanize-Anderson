import Critical.OriginMaskGrowth
import Critical.AlarmTapeCost
import Critical.AlarmMassInitial

/-! Uniform exponential decay for the actual initial resolvent,
including all insertions preceding the observation radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMaskDecayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

theorem face_decay (hj : j < s.grid.k) (z : ℕ → Ω) {σ : ℝ} (hs : 0 < σ)
    (ht : s.grid.t j ≤ σ^2) :
    Decay.Prepared ((h.stage j).V (restore W z)) σ heatCost := by
  let v := restore W z
  have hh (l : ℕ) : (h.play l l).V (h.deck l v) = (h.stage l).V v := by
    cases l with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 (k+1) v k (Nat.le_succ k) (fun _ => true)
  intro ψ k g hg
  rw [← hh j]
  exact Alarm.tape_cost h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j s.width s.rolling_good j hj hs ht (h.deck j v) g hg

theorem face_medium (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j) (z : ℕ → Ω)
    {σ : ℝ} (hs : 0 < σ) (ht : (h.contact hj.le hy).S = σ^2) :
    ∃ p : Medium (matrixHeat h.data.G h.cube) (matrixKinetic h.data.G h.cube)
      (σ^2) (10*q.setup.δ), p.step.R = (h.contact hj.le hy).G z ∧
        Decay.Prepared p.U σ heatCost := by
  let a := h.contact hj.le hy
  let b := h.stage j
  let v := restore W z
  let t := s.grid.onArc hj.le hy
  have hl : s.grid.t j ≤ σ^2 := t.before.trans_eq ht
  have hr := h.lower hj.le v (σ^2) hl (ht.symm.trans_le t.after)
  have he : b.A v = (matrixKinetic h.data.G h.cube).D +
      (b.V v).toLinearMap.comp UnitTorusDomain.subtype := by
    rw [← h.kinetic_stage]
    rfl
  have hc : Screen.corr a.a (σ^2) = a.a.L a.s := by
    change a.S = _ at ht
    rw [← ht,Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius a.a
      (Real.exp_pos _),Real.log_exp,neg_neg]
  have hi : IsDomainInverse (Local.op (matrixHeat h.data.G h.cube) (b.A v) (σ^2))
      (a.G z) := by
    change IsDomainInverse (Local.op a.a (a.b.A z) (σ^2)) (a.G z)
    rw [Local.op,hc]
    exact a.inverse z
  have hs' := b.symmetric v
  change Screen.Lower _ (Screen.form (b.A v)) _ _ at hr
  rw [he] at hr hs' hi
  refine ⟨⟨b.V v,b.symm v,⟨sq_pos_of_pos hs,hr,hs',a.G z,hi⟩⟩,rfl,?_⟩
  intro ψ k g hg
  exact h.face_decay hj z hs hl g hg

end Room
end Gauge
end Critical.Shield.Method.Vary
