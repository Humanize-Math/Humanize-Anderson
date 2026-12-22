import Critical.SpatialRestartMacroSeal
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance remoteWestReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance remoteWestReadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance remoteWestReadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)


open Shot
local notation "sizeᵧ" => (A^2/65538*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

theorem spin_west (hA : 65538 ≤ A) (r : s.Shot y) (hi : (head₁) < s.grid.k)
    (hV : b.EarlierSize k X v a H c) (hH : 0 < H)
    {E L : ℝ} (hh : SlotSize (h.contact r.bound r.arc) (sizeᵧ) L E) (p : Ends)
    (hx : 32769*(sizeᵧ) < dist p.1 p.2) :
    Capped ((ν₀).restrict (h.safe (head₁))) 128
      (fun z => Reading.report (h.contact r.bound r.arc).positive (b.earlierMark k X v a r z) p)
      (4096*L^11*Real.sqrt E*(H+‖kinetic v.2.1‖ +
        2*(Real.exp (c*A)*H))) := by
  let V := H+‖kinetic v.2.1‖
  let C := 4096*L^11*Real.sqrt E
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_one.trans hh.large) _)) (Real.sqrt_nonneg _)
  obtain ⟨Y,hY,hy⟩ := hV.2 _ r.bound
  have hh' : Bound ν₀ 128 (fun _ => V) V :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)))
  have ht := (hh'.add hY (by decide)).scale C
  rw [Real.norm_of_nonneg hC] at ht
  refine ⟨_,ht.mono_measure Measure.restrict_le_self,?_⟩
  have h₂ : Real.sqrt (s.grid.t ((head₁)+1)) ≤ 2*(sizeᵧ) :=
    (terminal_after hi r.arc).2.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le
        ((one_le_div (by norm_num : (0:ℝ) < 65538)).mpr
          (hA.trans (le_self_pow₀ (by linarith only [hA]) (by decide))))) (by norm_num))
  apply (ae_restrict_iff' (h.safe_meas r.bound)).mpr
  filter_upwards [b.terminal_reach k X v a hi,hy] with z hz hv hs'
  unfold earlierMark
  refine (hh.report_west v.2.1 (b.earlierJet k X v a (head₁) z)
    (z := z) hH hx ?_).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hC)
  intro u f hu hf
  rw [←inner_conj_symm]
  have he : (sizeᵧ) + Real.sqrt (s.grid.t ((head₁)+1)) + (sizeᵧ) < dist p.2 p.1 := by
    rw [dist_comm]
    linarith only [hx,h₂,Real.sqrt_nonneg (s.grid.t ((head₁)+1))]
  rw [show ⟪b.earlierJet k X v a (head₁) z (f:H₀),(u:H₀)⟫_ℂ = 0 from
    hz hs' hf hu he,map_zero]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
