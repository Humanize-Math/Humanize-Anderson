import Critical.TangentDuoGrid
import Critical.TangentSlotDirections

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSpreadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroSpreadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSpreadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include b in
theorem terminal_window :
    Tangent.Radii.window A D₀ + 2*annulus A θ + 1 ≤ A^2/2 := by
  have ha := s.large
  have hu : (2:ℝ)*annulus A θ ≤ A := by
    unfold annulus
    have hN := zero_lt_one.trans b.grid.fit.positive
    have hs := Nat.floor_le (by positivity : 0 ≤ A^(θ/2)/2)
    have hq := (Real.rpow_le_rpow_of_exponent_le b.grid.fit.positive.le
      (show θ/2 ≤ 1 by linarith only [b.grid.fit.power_le])).trans_eq (Real.rpow_one A)
    linarith only [hs,hq]
  nlinarith only [b.ready.step,ha,hu]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_channel (hw : A ≤ -w.1) (hφ : 4*φ.radius ≤ A)
    (hm : 2*m.d.φ.radius ≤ A) (hl : l ≤ s.grid.k) (e : Fin (l+1)) (u : Fin (endIndex))
    (hi : e.val ≤ (level) u) :
    (h.channels l e).ε*(h.channels l e).φ.radius ≤ A^2/2/(b.grid.cells u:ℝ) := by
  have ha := s.pos
  have ht := (b.grid.interval u).2
  have hβ := q.beta
  have hr := Real.exp_pos (b.grid.atTime u)
  have hc : Real.exp (b.grid.atTime u)/2 ≤ (b.grid.cells u:ℝ)⁻¹ :=
    (ceil_radius (ht.trans (by nlinarith only [mul_pos hβ ha]))).1
  have h₂ : A ≤ A^2/4 := by nlinarith only [s.large]
  have h₃ : A*Real.exp (b.grid.atTime u) ≤ A^2/2/(b.grid.cells u:ℝ) := by
    rw [div_eq_mul_inv _ (b.grid.cells u:ℝ)]
    exact (mul_le_mul_of_nonneg_right h₂ hr.le).trans (by
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg A)])
  refine le_trans ?_ h₃
  rw [mul_comm A]
  rw [channels]
  split
  · have he : h.data.i.ε ≤ 2*Real.exp (b.grid.atTime u) := by
      rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1]
      have hq := Real.exp_le_exp.mpr (neg_le_neg hw)
      have hs := b.grid.fit.first.1
      have hh : Tangent.Radii.radius A A θ 0 ≤ Real.exp (b.grid.atTime u) :=
        (Real.log_le_iff_le_exp (b.grid.fit.pos (Nat.zero_le _))).mp (b.grid.interval u).1
      have hn := Real.one_le_rpow b.grid.fit.positive.le (by norm_num : (0:ℝ) ≤ 1/100)
      linarith only [hq,hs,hh,le_mul_of_one_le_right (Real.exp_pos (-A)).le hn]
    change h.data.i.ε*φ.radius ≤ _
    exact (mul_le_mul_of_nonneg_right he φ.radius_nonneg).trans
      (by linarith only [mul_le_mul_of_nonneg_left hφ hr.le,
        mul_nonneg hr.le φ.radius_nonneg])
  · have he := (s.grid.logPoint_mono hi).trans (s.flat_shot b.grid u).arc.1
    rw [Mesh.logPoint,min_eq_left ((Nat.le_of_lt_succ e.isLt).trans hl)] at he
    have hu := (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (s.grid.pos _))).mp he
    exact mul_le_mul hu (by linarith only [hm,m.d.φ.radius_nonneg]) m.d.φ.radius_nonneg hr.le

theorem terminal_term (k : ℕ) (X : Column) :
    ∀ᵐ z ∂ν₀, ∀ p ∈ (b.terminalMotion k X).pairs.active,
      Integrable (fun t => (b.terminalMotion k X).perturb.term t p z) volume := by
  let d := b.terminalMotion k X
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  refine (ae_ball_iff d.pairs.active.countable_toSet).mpr (fun p hp => ?_)
  have hu := term_lp W d.measures (d.pairs.stencil (last))
    (ν:= (volume : Measure UnitTorus)) p hp 1
  rw [Nat.cast_one,memLp_one_iff_integrable] at hu
  exact hu.prod_right_ae

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_guard (x : UnitTorus) (l : ℕ) (R : ℝ) :
    IsClosed {u : D₁ | ∀ b ≤ l, ∀ y, dist y x ≤ R → h.bareSpot (π₁) b u y = 0} := by
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  let c := h.channels b (Fin.last b)
  let T := c.lift.comp ((π₁) b)
  exact isClosed_eq ((continuous_eval_const y).comp
    (c.signal.subtypeL.continuous.comp T.continuous)) continuous_const

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
