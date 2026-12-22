import Critical.SpatialRestartMacroSteps

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroCoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroCoreSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroCoreBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_after (hi : i < s.grid.k) (ht : t ∈ s.grid.arc i) :
    Real.sqrt (s.grid.t i) ≤ Real.exp t ∧ (t₀) ≤ 2*Real.exp t := by
  have hh := (s.grid.onArc hi.le ht).before
  change s.grid.t i ≤ RealAxis.HeatSymbol.time (-t) at hh
  rw [RealAxis.HeatSymbol.time,neg_neg] at hh
  refine ⟨Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hh⟩,Real.sqrt_le_iff.mpr ?_⟩
  refine ⟨by positivity, (s.grid.step i hi).2.trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hh
    (s.grid.pos _).le (by norm_num)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_core (hw : A ≤ -w.1) (hi : i < s.grid.k)
    (ht : t ∈ s.grid.arc i) (hh : (level) k ≤ i)
    (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A)
    (hL : 1 ≤ L) (hd : 20*m.dependency ≤ 163850*L)
    (hR : 163850*(w₀) ≤ R) :
    0 < R/5 + (cost₀) ∧ 2*(R/5 + (cost₀))+2*m.padding φ h.data.i s.grid i ≤ R ∧
    ∀ a : Fin (endIndex), a.val < k → R/2 + (4*A)/b.grid.cells a + (4*A)/2/b.grid.cells a ≤ R := by
  obtain ⟨ht₀,ht₁⟩ := terminal_after hi ht
  have ha := s.pos
  have hx := Real.exp_pos t
  have hR' : 163850*(A*Real.exp t) ≤ R := by
    refine le_trans ?_ hR
    rw [mul_assoc L]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hL) (by norm_num)
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR'
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  have hb : (cost₀) ≤ m.dependency*A*Real.exp t := by
    have := m.dependency_pos
    have := s.pos
    cases i with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ i =>
      refine (m.cost_bound s.grid (zero_lt_one.trans_le hn) i (Nat.lt_of_succ_lt hi)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le s.pos.le) m.dependency_pos.le)
        (ht₀) (Real.sqrt_nonneg _) (mul_pos m.dependency_pos s.pos).le

  have he (j : ℕ) (hj : (level) j ≤ i) : Real.exp (b.grid.atTime j) ≤ 2*Real.exp t := by
    have hu := (s.flat_shot b.grid j).arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hj))
    rw [Mesh.logPoint,min_eq_left hi] at hu
    exact (Real.exp_le_exp.mpr hu).trans ((Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))).le.trans ht₁)
  have hε : h.data.i.ε ≤ 4*Real.exp t := by
    rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1]
    have hq := Real.exp_le_exp.mpr (neg_le_neg hw)
    have hs := b.grid.fit.first.1
    have he₀ := (Real.log_le_iff_le_exp (b.grid.fit.pos (Nat.zero_le _))).mp (b.grid.interval k).1
    have hn' := Real.one_le_rpow b.grid.fit.positive.le (by norm_num : (0:ℝ) ≤ 1/100)
    linarith only [hq,hs,he₀,he k hh,le_mul_of_one_le_right (Real.exp_pos (-A)).le hn']
  have hp : m.padding φ h.data.i s.grid i ≤ A*Real.exp t := by
    unfold Method.padding
    refine max_le ?_ ?_
    · exact (mul_le_mul_of_nonneg_right hε φ.radius_nonneg).trans
        (by linarith only [mul_le_mul_of_nonneg_right hφ hx.le])
    rw [mul_comm (t₀)]
    exact (mul_le_mul_of_nonneg_left ht₁ m.d.φ.radius_nonneg).trans
      (by linarith only [mul_le_mul_of_nonneg_right hm hx.le])
  have hy : 20*(cost₀) ≤ R := by
    linarith only [hR,hb,mul_le_mul_of_nonneg_right hd (mul_pos ha hx).le]
  refine ⟨by positivity,by linarith only [hR',hp,hy,hr],?_⟩
  intro a hak
  have hβ := q.beta
  have ht' := (b.grid.interval a).2
  have hcell : (b.grid.cells a:ℝ)⁻¹ ≤ Real.exp (b.grid.atTime a) :=
    (ceil_radius (ht'.trans (by nlinarith only [mul_pos hβ ha]))).2
  have h₀ := hcell.trans (he a ((b.terminal_levels hak.le).trans hh))
  rw [div_eq_mul_inv (4*A) (b.grid.cells a:ℝ), div_eq_mul_inv (4*A/2) (b.grid.cells a:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left h₀ ha.le,hR',hr]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
