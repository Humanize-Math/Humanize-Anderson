import Critical.TangentStartTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchZonesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchZonesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

structure Zones (p : s.Shot y) (h : s.Room w) (C σ : ℝ) : Prop where
  regular : Regular (h.contact p.bound p.arc) C
  positive : 0 < A
  big : 1 ≤ X₀
  cost : 0 ≤ D₀
  reserve : (h.contact p.bound p.arc).S*s.reserve ≤ D₀*A
  budget : D₀*A ≤ X₀
  fee : D₀*A*((C+1)*X₀⁻¹) ≤ 1/A
  derivative : C*(4*X₀^2*((C+1)*(X₀⁻¹)^3)) ≤ 1/A
  speed : (1+amplification m)^(s.grid.firstFace y) ≤ X₀
  distant : Remote (ν₁) (h.earlier (s.grid.firstFace y)) 512 (X₀⁻¹) (A^2*σ)
  dynamic : ∀ v, Remote (ν₁) (h.earlierJet (s.grid.firstFace y) v) 256 ((X₀⁻¹)^3) (A^2*σ)
  free : ∀ x, Patch (fun _ : ℕ → Ω => Start.free (h.contact p.bound p.arc) x)
    C (A^2*σ) (X₀⁻¹) x
  actual : ∀ x, Patch (resolved (h.contact p.bound p.arc) x) C (A^2*σ) ((X₀⁻¹)^3) x

theorem Zones.prior {p : s.Shot y} {h : s.Room w} (r : p.Zones h C σ) :
    ∀ z, (h.contact p.bound p.arc).S*‖h.earlier (s.grid.firstFace y) z‖ ≤ D₀*A := by
  intro z
  exact (mul_le_mul_of_nonneg_left (h.prior_size p.bound p.arc z)
    (h.contact p.bound p.arc).positive.le).trans r.reserve

theorem Zones.before {p : s.Shot y} {h : s.Room w} (r : p.Zones h C σ) (x : UnitTorus) :
    let a := h.contact p.bound p.arc
    let j := s.grid.firstFace y
    Major (ν₁) (h.safe j) 512 (fun z => a.S*‖h.earlier j z (Start.free a x)‖) (1/A) ∧
      Major (ν₁) (h.safe j) 512 (fun z => a.S*‖h.earlier j z (resolved a x z)‖) (1/A) := by
  intro a j
  have hc := zero_le_one.trans r.regular.big
  have hd := mul_nonneg r.cost r.positive.le
  have hp := inv_nonneg.mpr (zero_le_one.trans r.big)
  have he : D₀*A*(C*X₀⁻¹+X₀⁻¹) ≤ 1/A := le_trans (le_of_eq (by ring)) r.fee
  refine ⟨(r.distant.fixed hp hc hp hd r.prior (r.free x)).less he,?_⟩
  have hh : Patch (resolved a x) C (A^2*σ) (X₀⁻¹) x := by
    intro z
    have hu := (r.actual x) z
    exact ⟨hu.1,hu.2.trans (pow_le_of_le_one hp (inv_le_one_of_one_le₀ r.big) (by decide))⟩
  exact (r.distant.fixed hp hc hp hd r.prior hh).less he
end Shot
end Gauge
end Critical.Shield.Method.Vary
