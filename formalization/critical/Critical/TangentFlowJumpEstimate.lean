import Critical.TangentFlowJumpPlane
import Critical.TangentFlowJumpSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpEstimateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpEstimateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def impulse (h : s.Room w) (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (v : Input) (k : I) (z : ℕ → Ω) :=
  Shot.sandwich (h.contact hj hy) z v.2.1 (h.jet v s.surface j z) (e k)

def directCharge (h : s.Room w) (hj : j < s.grid.k) (v : Input) (i k : I) (L : ℝ) :=
  let σ := Real.sqrt (s.grid.t (j+1))
  let t := s.grid.logPoint (j+1)
  let a := h.impulse hj.le (show t ∈ s.grid.arc j from
    ⟨s.grid.logPoint_mono (Nat.le_succ j),le_rfl⟩) v k
  let b := h.impulse hj (show t ∈ s.grid.arc (j+1) from
    ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩) v i
  ∀ x, Capped ((ν₀).restrict (h.safe (j+1))) 8 (fun z => ballNorm x (2*σ) (a z)) L ∧
    Capped ((ν₀).restrict (h.safe (j+1))) 8 (fun z => ballNorm x (2*σ) (b z)) L

theorem jump_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → ∀ {j : ℕ} (hj : j < s.grid.k),
      2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 →
      ∀ {τ ρ : ℝ}, h.Activation (j+1) τ → 0 ≤ τ → 0 ≤ ρ → 9^4*τ ≤ ρ^4 →
      ∀ {i k : I} {v : Input} {L K : ℝ},
      h.directCharge hj v i k L → h.localSpeed j v (h.safe (j+1)) K →
      Major (ν₁) (h.safe (j+1)) 1 (fun z => ‖(h.jumpInsertion j v i k).tangent z‖)
        (Shot.priceAt s j*ρ*((6*L*C+K*C^2)*
          Cubic.spread (s.grid.t (j+1)) i k)) := by
  obtain ⟨C,hC,hc⟩ := jump_waves W φ m B
  refine ⟨C,hC,?_⟩
  intro A w s h hw j hj hπ τ ρ ha hp hr hr' i k v L K hu hv
  let t := s.grid.logPoint (j+1)
  have he : t ∈ s.grid.arc j := ⟨s.grid.logPoint_mono (Nat.le_succ j),le_rfl⟩
  have hf : t ∈ s.grid.arc (j+1) := ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩
  have hs := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have ht : RealAxis.HeatSymbol.time (-t) = (Real.sqrt (s.grid.t (j+1)))^2 := by
    rw [RealAxis.HeatSymbol.time,neg_neg,show t = s.grid.logPoint (j+1) from rfl,
      Mesh.logPoint,min_eq_left hj,Real.exp_log hs]
  have hw' := (Real.sq_sqrt (s.grid.pos (j+1)).le).trans_le (s.grid.unit _ hj)
  have hi := h.push_patch (k:=k) (v:=v) (V:=fun z => h.tangentJet j z v)
    hw hj.le he ht hw' hs (h.safe_meas hj) (Shot.later_safe h (Nat.le_succ j))
    (.of_forall fun _ => Or.inl rfl) (fun x => (hu x).1)
  have ho := h.push_patch (k:=i) (v:=v) (V:=fun z => (h.tangentJet (j+1) z v).adjoint)
    hw hj hf ht hw' hs (h.safe_meas hj) (Set.Subset.refl _)
    (.of_forall fun _ => Or.inr rfl) (fun x => (hu x).2)
  rw [Real.sq_sqrt (s.grid.pos _).le] at hi ho
  exact (h.jump_marked hw hj ha hp hr hr' hv
    (hc h hj hπ k _).1 (hc h hj hπ i _).2 hi ho).less
      (le_of_eq (by unfold jumpWeight Cubic.spread;ring))

end Room
end Gauge
end Critical.Shield.Method.Vary
