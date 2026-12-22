import Critical.SpatialRestartMacroLinear
import Critical.TangentSlotNearCut

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroLocalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroLocalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

local notation "r₁" => A^(θ/2)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include b in
theorem terminal_span (hθ : 0 < θ) :
    Tangent.Radii.window A D₀ + 2*annulus A θ + 1 ≤ (4*(r₁))/2 := by
  have he := Real.one_le_rpow b.grid.fit.positive.le (by positivity : 0 ≤ θ/2)
  have hh : (annulus A θ:ℝ) ≤ (r₁)/2 := Nat.floor_le (by positivity)
  linarith only [he,hh,b.ready.step]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_local_cell (hw : A ≤ -w.1) (hl : l < s.grid.k)
    (ht : t ∈ s.grid.arc l) (hh : (level) k ≤ l) (hθ : 0 < θ)
    (hφ : 2*φ.radius ≤ (r₁)) (hm : m.d.φ.radius ≤ (r₁))
    (hR : 80*(r₁)*Real.exp t ≤ R) :
    Real.sqrt (s.grid.t l) ≤ R ∧ 0 < R ∧
    (∀ i ≤ l, 10*m.padding φ h.data.i s.grid i ≤ R) ∧
    ∀ a : Fin (endIndex), a.val < k → R/2 + (4*(r₁))/b.grid.cells a + (4*(r₁))/2/b.grid.cells a ≤ R := by
  have hp := Real.one_le_rpow b.grid.fit.positive.le (by positivity : 0 ≤ θ/2)
  have ha := s.pos
  have hx := Real.exp_pos t
  obtain ⟨ht₀,ht₁⟩ := terminal_after hl ht
  have hu := mul_le_mul_of_nonneg_right hp hx.le
  have hr : 0 < R := by linarith only [hR,hu,hx]
  have he (j : ℕ) (hj : (level) j ≤ l) : Real.exp (b.grid.atTime j) ≤ 2*Real.exp t := by
    have hu := (s.flat_shot b.grid j).arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hj))
    rw [Mesh.logPoint,min_eq_left hl] at hu
    exact (Real.exp_le_exp.mpr hu).trans ((Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))).le.trans ht₁)
  have hs : h.data.i.ε ≤ 4*Real.exp t := by
    rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1]
    have hq := Real.exp_le_exp.mpr (neg_le_neg hw)
    have hs := b.grid.fit.first.1
    have he₀ := (Real.log_le_iff_le_exp (b.grid.fit.pos (Nat.zero_le _))).mp (b.grid.interval k).1
    have hn' := Real.one_le_rpow b.grid.fit.positive.le (by norm_num : (0:ℝ) ≤ 1/100)
    linarith only [hq,hs,he₀,he k hh,le_mul_of_one_le_right (Real.exp_pos (-A)).le hn']
  refine ⟨by linarith only [hR,ht₀,hu,hx],hr,?_,?_⟩
  · intro j hj
    have hs' := (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hj) hl)).trans ht₁
    unfold Method.padding
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10)]
    refine max_le ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_right hs φ.radius_nonneg,
        mul_le_mul_of_nonneg_right hφ hx.le,hR,hr]
    · linarith only [mul_le_mul_of_nonneg_right hs' m.d.φ.radius_nonneg,
        mul_le_mul_of_nonneg_right hm hx.le,hR,hr]
  intro a hak
  have hβ := q.beta
  have ht' := (b.grid.interval a).2
  have hcell : (b.grid.cells a:ℝ)⁻¹ ≤ Real.exp (b.grid.atTime a) :=
    (ceil_radius (ht'.trans (by nlinarith only [mul_pos hβ ha]))).2
  have h₀ := hcell.trans (he a ((b.terminal_levels hak.le).trans hh))
  rw [div_eq_mul_inv (4*(r₁)) (b.grid.cells a:ℝ), div_eq_mul_inv (4*(r₁)/2) (b.grid.cells a:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hp),hR,hr]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
