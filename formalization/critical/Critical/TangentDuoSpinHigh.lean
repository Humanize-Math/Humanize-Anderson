import Critical.TangentDuoSpinAccept
import Critical.TangentDuoWide
import Critical.AnnulusFrozenRetention

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinHighInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance duoSpinHighSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinHighBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_jet_high (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ M : ℝ} (_d : FlatBoard h θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ X : Column, ∀ l ≤ s.grid.k, Even.Capped ν₀ 256 (fun z =>
        h.tangentJet l z (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X))
        (Real.exp ((historyExponent m+10)*A)*‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖) := by
  have hh := amplification_nonneg m
  filter_upwards [Room.weight_high (by decide : 0 < 256) W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop basisCharge)] with A he hC
  intro s w h θ M d hl hg X l hℓ
  let v := forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X
  let a := h
  have ha := he a d.room hl
  have h₁ : ∀ᵐ z ∂ν₀, ‖a.tangentJet l z v‖ ≤
      basisCharge * (1+amplification m)^s.grid.k * ‖v‖ * ‖a.firstWeight z‖ := by
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (a.firstWeight_nn z)]
    exact a.capped_tangent hℓ hg hM z v
  have hc := basisCharge_nn
  refine (ha.capped.weighted (by positivity) h₁).mono ?_
  have h₂ : (1+amplification m)^s.grid.k ≤ Real.exp (q.setup.loss.K*A*amplification m) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) s.grid.k).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right s.grid.count hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hC h₂ (by positivity) (Real.exp_pos _).le) (norm_nonneg v)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm _ ‖v‖,←Real.exp_add,←Real.exp_add]
  unfold v historyExponent
  ring_nf




structure SpinSharp (i : ℕ) (X : Column) (Y : ℝ) : Prop where
  kinetic : kineticCost s * ‖(forward (r₀) w.2.1.2.1 X)‖ ≤ Y
  tangent : Capped ν₀ 256 (fun z => h.tangentJet ((level) i) z ((forward (r₀) w.2.1.2.1 X))) Y
  motion : Capped ν₀ 256 (b.spinU i X) Y

theorem spin_high (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (p : FlatBoard h θ D₀)
      {X : Column} {H : ℝ}, 0 ≤ H → ‖x.2.1‖ ≤ 1 →
      let v := forward (Tangent.Radii.radius A A θ 0) x.2.1 X
      ‖v‖ ≤ Real.exp (7*A)*H →
      (v ≠ 0 → |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H) →
      ∀ i, p.SpinSharp i X (Real.exp ((historyExponent m+52)*A)*H) := by
  filter_upwards [Room.coord_small (W:=W) (B:=B) φ m, spin_jet_high W φ m B hh,
    annularGain_large 128,Gauge.account W φ m B,eventually_ge_atTop (4*φ.radius)]
    with A hc he ha hs hφ
  intro s x h θ D₀ p X H hH h₁ v hv hf i
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  let l := s.grid.firstFace (p.grid.atTime i)
  have hl : l ≤ s.grid.k := (s.flat_shot p.grid i).bound
  have hK : kineticCost s ≤ Real.exp ((10+1)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans (bill_price (hs s) le_rfl)
  constructor
  · refine (mul_le_mul hK hv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [s.pos,mul_nonneg (historyExponent_nonneg m) s.pos.le])) hH
  · refine (he p (by change A/2 ≤ -(-A); linarith only [s.pos]) h₁ X _ hl).mono ?_
    refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH
  · by_cases hv' : v = 0
    · refine ⟨_,(Bound.zero (H:=ℝ)).mono (by positivity),?_⟩
      filter_upwards [p.quiet_response (X:=X) hv' i l] with z hz
      change ‖Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X •
        (p.terminalMotion i X).response l z‖ ≤ _
      simp [hz]
    refine ((p.terminal_response_256 i X hl (hc h heps _ _ hl) ha).weighted hH ?_).mono ?_
    · filter_upwards with z
      unfold spinU
      exact (norm_smul_le (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X)
        ((p.terminalMotion i X).response l z)).trans
          (mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).le.trans (hf hv')) (norm_nonneg _))
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
