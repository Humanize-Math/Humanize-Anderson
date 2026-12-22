import Critical.TangentFlowSpacePairDebit
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpacePairInsertInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpacePairInsertTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open Outer.Block Outer.Start Metric Tangent.Even
local notation "ν₁" => Seed.product P

namespace Room


variable (h : s.Room w) (U V : (ℕ → Ω) → Op) (c : ℝ)
def pulseCharge (hj : j < s.grid.k) (v : Input) (k : I) (L : ℝ) :=
  let σ := Real.sqrt (s.grid.t (j+1))
  let a := h.contact hj.le (s.grid.arc_right j)
  let b := h.contact hj (s.grid.arc_left (j+1))
  ∀ x, Capped ((ν₀).restrict (h.safe (j+1))) 8 (fun z =>
      ballNorm x (2*σ) (Shot.sandwich a z v.2.1 (h.correctedJet U c j v z) (e k))) L ∧
    Capped ((ν₀).restrict (h.safe (j+1))) 8 (fun z =>
      ballNorm x (2*σ) (Shot.sandwich b z v.2.1 (h.correctedJet V c (j+1) v z).adjoint (e k))) L

theorem pulse_price (hj : j < s.grid.k) (hπ : 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1)
    (ha : h.Activation (j+1) τ) (hp : 0 ≤ τ) (hr : 0 ≤ ρ) (hr' : 9^4*τ ≤ ρ^4)
    {k : I} (σ : ℝ) (X : Bloc)
    (hs : h.AlignedJets U V c j (forward σ w.2.1.2.1 X))
    (hu : h.pulseCharge U V c hj (forward σ w.2.1.2.1 X) k L)
    (hv : h.pulseSpeed U c j (forward σ w.2.1.2.1 X) (h.safe (j+1)) K) :
    let C₀ := (jump_waves W φ m B).choose
    Major (ν₁) (h.safe (j+1)) 1 (fun z => ‖(h.rotatedBand U V c hj σ X k k).tangent z‖)
      (Shot.priceAt s j*ρ*((6*L*C₀+K*C₀^2)*Cubic.spread (s.grid.t (j+1)) k k)) := by
  intro C₀
  let v := forward σ w.2.1.2.1 X
  have hc := (jump_waves W φ m B).choose_spec.2 h hj hπ k (h.safe (j+1))
  let t := s.grid.logPoint (j+1)
  have he : t ∈ s.grid.arc j := ⟨s.grid.logPoint_mono (Nat.le_succ j),le_rfl⟩
  have hf : t ∈ s.grid.arc (j+1) := ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩
  have hσ := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have ht : RealAxis.HeatSymbol.time (-t) = (Real.sqrt (s.grid.t (j+1)))^2 := by
    rw [RealAxis.HeatSymbol.time,neg_neg,show t = s.grid.logPoint (j+1) from rfl,
      Mesh.logPoint,min_eq_left hj,Real.exp_log hσ]
  have hw' := (Real.sq_sqrt (s.grid.pos (j+1)).le).trans_le (s.grid.unit _ hj)
  have hi := h.corrected_patch (k:=k) (v:=v) (V:=h.correctedJet U c j v)
    hj.le he ht hw' hσ (h.safe_meas hj) (fun x => (hu x).1)
  have ho := h.corrected_patch (k:=k) (v:=v) (V:=fun z => (h.correctedJet V c (j+1) v z).adjoint)
    hj hf ht hw' hσ (h.safe_meas hj) (fun x => (hu x).2)
  rw [Real.sq_sqrt (s.grid.pos _).le] at hi ho
  exact (h.pulse_marked U V c σ X hj ha hp hr hr' hv hs hc.1 hc.2 hi ho).less
      (le_of_eq (by unfold jumpWeight Cubic.spread C₀;ring))

end Room
end Gauge
end Critical.Shield.Method.Vary
