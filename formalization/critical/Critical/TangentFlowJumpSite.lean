import Critical.TangentFlowJumpSparse
import Critical.TangentFlowJumpWave

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpSiteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpSiteTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Outer.Block Outer.Start
local notation "ν₁" => Seed.product P

namespace Room

def jumpWeight (t C : ℝ) (i : I) := C*(1+t*frequency i)
local notation "r" => Real.sqrt (s.grid.t (j+1))

theorem jump_waves (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (h : s.Room w)
      {j : ℕ}, j < s.grid.k → 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 →
      ∀ (k : I) (E : Set (ℕ → Ω)),
      PatchBound (ν₁) E (Real.sqrt (s.grid.t (j+1))) (jumpWeight (s.grid.t (j+1)) C k)
        (fun z => h.inWave j z k) ∧
      PatchBound (ν₁) E (Real.sqrt (s.grid.t (j+1))) (jumpWeight (s.grid.t (j+1)) C k)
        (fun z => h.outWave j z k) := by
  obtain ⟨C,hC,hc⟩ := wave_patch W φ m B
  refine ⟨C,hC,?_⟩
  intro A w s h j hj hπ k E
  let t := s.grid.logPoint (j+1)
  have he : t ∈ s.grid.arc j := ⟨s.grid.logPoint_mono (Nat.le_succ j),le_rfl⟩
  have hf : t ∈ s.grid.arc (j+1) := ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩
  have hs := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have ht : RealAxis.HeatSymbol.time (-t) = (Real.sqrt (s.grid.t (j+1)))^2 := by
    rw [RealAxis.HeatSymbol.time,neg_neg,show t = s.grid.logPoint (j+1) from rfl,
      Mesh.logPoint,min_eq_left hj,Real.exp_log hs]
  have hi := hc h hj.le he hs hπ ht k E
  have ho := hc h hj hf hs hπ ht k E
  rw [Real.sq_sqrt (s.grid.pos (j+1)).le] at hi ho
  exact ⟨hi,ho⟩

theorem jump_ordinary (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (h : s.Room w)
      {j : ℕ}, j < s.grid.k → 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 →
      ∀ {τ ρ : ℝ}, h.Activation (j+1) τ → 0 ≤ τ → 0 ≤ ρ → 9^4*τ ≤ ρ^4 →
      ∀ (i k : I) (v : Input),
      Major (ν₁) Set.univ 1 (fun z => ‖(h.jumpInsertion j v i k).value z‖)
        (Shot.priceAt s j * ρ * jumpWeight (s.grid.t (j+1)) C k *
          jumpWeight (s.grid.t (j+1)) C i) := by
  obtain ⟨C,hC,hc⟩ := jump_waves W φ m B
  refine ⟨C,hC,?_⟩
  intro A w s h j hj hπ τ ρ ha hp hr hr' i k v
  have he := h.mark_value (E:=Set.univ) hj ha hp (sq_nonneg ρ) (hr'.trans_eq (by ring))
  have hu : Real.sqrt (s.grid.t (j+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hj).trans_eq (one_pow _).symm⟩
  refine (he.vector (Real.sqrt_pos.mpr (s.grid.pos (j+1))) hu hr
    (hc h hj hπ k Set.univ).1 (hc h hj hπ i Set.univ).2).mono le_rfl (.of_forall fun z => ?_)
  simp only [jumpInsertion,Cubic.jumpSlot,h.jump_value,norm_neg]
  exact le_rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
