import PaperAlignment.PowerNaturalZLocal

/-! No internal price, margin or terminal-jet estimate is assumed in this statement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance naturalPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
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

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance naturalPhysicalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance naturalPhysicalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false

theorem T_onemotion_natural (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ D₀ N : ℝ, 0 < θ → ∀ dP : ℕ,
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)}
        (b : FlatBoard h θ D₀), Trajectory.Body.Safe β (2*J) A x →
        Through (s.sample x) P (-β*A) (2*R) →
        ∀ {X : Column} {H : ℝ}, 0 ≤ H →
        ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (7*A)*H →
        (forward (Tangent.Radii.radius A A θ 0) x.2.1 X ≠ 0 → |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H) →
        ∀ i < b.grid.part.count, ∀ {V L : ℝ}, Real.exp (-A) * H ≤ V →
        0 ≤ L → b.NatSignalAt dP i X (s.flat_shot b.grid i) L →
        b.NaturalLocal i X dP x.2.1 V N L := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  filter_upwards [p.sensorSetup φ W,Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ)]
    with B hg hw hb
  obtain ⟨d⟩ := Alarm.Direct.exists_list
  obtain ⟨i,hcal,_⟩ := (Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb d).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B d i
  have hh : 103 < m.H := by unfold m; rw [hcal.score]; norm_num
  have hδ : q.δ ≤ β := hcal.gap.le
  obtain ⟨b⟩ := hcal.family
  have hg' := hg d i
  have hY : 0 ≤ crudePrice m := (by positivity : 0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have hs := terminal_safe hY b hh hb hδ p.tiny hT hg'.half hcal.screens
  have hw' := hw q m hcal.step
  have hc := spin_calibration W φ m hb b hg'.base hg'.full hg'.half hcal.screens
    hT hh hδ p.tiny hw'
  refine ⟨q,m,hw',?_⟩
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [hc,ht.eventually hs] with R hr hr'
  filter_upwards [hr,ht.eventually hr'] with J hj hj'
  intro θ D₀ N hθ dP
  filter_upwards [hj,hj',NaturalLocal_of_size dP W φ m B N θ D₀ hθ,
    terminal_size W φ m B hcal.basis.normalized (by linarith only [hh])] with A ha ha' hZ hsize
  intro s x h f hx hf X H hH hv hX j hj V L hV hL hsig
  have hP : (-A,x,0) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  have hg₀ : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  have hq : x.2.1^2 * A ≤ 64 := by
    have hu := pow_le_pow_left₀ (Real.pi_pos.trans_le hx.strength.1).le
      (hx.strength.2.trans (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8)) 2
    rw [mul_pow,Real.sq_sqrt s.pos.le] at hu
    norm_num at hu
    exact hu
  have hga : 1 ≤ x.2.1*A := by
    have ht : Real.sqrt A ≤ A := Real.sqrt_le_iff.mpr ⟨s.pos.le,
      (le_self_pow₀ (by linarith only [s.large] : 1 ≤ A) (by decide : 2 ≠ 0))⟩
    exact (by linarith only [Real.two_le_pi] : 1 ≤ Real.pi).trans
      (hx.strength.1.trans (mul_le_mul_of_nonneg_left ht hg₀.le))
  have hg1 : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    nlinarith only [hq,mul_le_mul_of_nonneg_right s.large (sq_nonneg x.2.1)]
  refine hZ f hj hg₀ hga hH ?_ ?_ ?_ hV hL hsig
  · by_cases hz : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = 0
    · exact f.spin_quiet_size hz hH j
    exact hsize f hH hg1 hv (hX hz) j
  · refine ha' h hx hf _ ?_
    have hb' := f.terminal_levels hj.le
    change s.grid.firstFace (f.grid.atTime j) ≤ s.grid.firstFace (f.grid.atTime f.grid.part.count) at hb'
    rwa [f.grid.last] at hb'
  exact ha h f.room hP (hq.trans (by norm_num)) hf (s.flat_shot f.grid j) (f.terminal_before hj)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary


