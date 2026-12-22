import PaperAlignment.EarlierKernelCut
import PaperAlignment.PowerLensFirstResult
import PaperAlignment.EarlierUniScalarMatch

/-! Unconditional mass, kinetic and covariance readings versus their restricted versions. The initial board determines the exceptional set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierKernelCompareUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open TwoLoop.Return.Difference TwoLoop.Physical
open Tangent.Anchored
open scoped ENNReal
local notation "load₀" => d.physicalReadings
local notation "Grid₄" => Grid 4
local notation "endLev" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "k₀" => level s N θ
variable {X : TangentV} {H σ : ℝ}


local notation "idx₀" => Nat.zero_le (endIndex)

open Shot FreeSum LinearFlow
open Amplitude (startScalars startTrial startSize)

def KernelCompare : Prop :=
  d.KernelFinite ∧
  ∀ {a b : ℝ}, |a| ≤ A → |b| ≤ A → ∀ x : TangentV,
    let X := Tangent.Match.trial a b w.2.1.2.1 x
    let H := trialInput w.2.1.2.1 ⌊A⌋₊ x
    let T := d.physicalReadings
    |d.anchorMass (idx₀) (idx₀) X - T.m 0 X| +
      |d.anchorKinetic (idx₀) (idx₀) X - Amplitude.axisRead (T.z 0 X)| ≤ Real.exp (-2*A)*H ∧
    |d.anchorCov (idx₀) (idx₀) X - T.b 0 X| ≤ Real.exp (-2*A)*H

theorem kernel_compare (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      Regime C N θ → w ∈ Plate β J A →
      0 < w.2.1.2.1 → w.2.1.2.1^2 * N ≤ 64 →
      (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+2+60)*A)) →
      d.KernelCompare := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 (Gauge.account W φ m B)
  have ht : (0:ℝ) < 1/100 := by norm_num
  filter_upwards [crude_exact_rows ht le_rfl W φ m B hh,retention W φ m B hh,
    charged_moment W φ m B hh,row_budget W φ m B,
    eventually_ge_atTop U,eventually_ge_atTop (8*((2+1)+B+1)+2),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (‖obs 0‖*(4/β^2))),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Room.crudeReserve q B)),
    eventually_ge_atTop (2000:ℝ)] with N hrow hret hhigh hbudget hA hB hprice hres hN
  intro A θ M C J s w d hr hp hg hq hs
  have ha := d.fit.low
  have hA₁ : 2000 ≤ A := hN.trans ha
  have hA₂ : 3 ≤ A := by linarith only [hA₁]
  have hw : A/2 ≤ -w.1 := by linarith only [hp.1,ha,hN]
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    exact (hr.weak hg hq).trans (Real.rpow_le_one_of_one_le_of_nonpos hr.ready.large (by norm_num))
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hj : 0 < Tangent.Radii.count N A θ := by exact_mod_cast d.fit.blocks
  have hrare := (measureReal_mono (compl_subset_compl.mpr (d.safe _ hj))).trans hs
  have h₀' : |(0:ℝ)| ≤ A := by rw [abs_zero];exact s.pos.le
  refine ⟨d.kernel_finite ht hg (fun x => ⟨_,(hrow d hr hp hg hq h₀' h₀' x).1⟩),?_⟩
  intro a b h₁ h₂ x X H T
  have hX := d.trial_budget_floor hp hr hg hq h₁ h₂ hn (Nat.floor_le s.pos.le) x
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  have hu := Real.exp_le_exp.mpr ha
  constructor
  · have hb := d.kernel_exp_error ht (hrow d hr hp hg hq h₁ h₂ x).1 hH hA₁
      (hres.trans hu) (Nat.zero_le _) hrare
    exact hb.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [hA₁])) hH)
  rw [d.anchor_covariance]
  obtain ⟨hb₁,hb₂,hb₃⟩ := hbudget d hp
  have hcap := d.rowVelocity_high hj.le X (hret d hw hv)
    (hhigh d hw hv X hX.global) hX.global hA₂ (hB.trans ha) (hprice.trans hu)
  have hc := d.source_covariance_close hj.le X (hU A (hA.trans ha) s)
    hb₁ hb₂ hb₃ hX.nn hA₂ hcap (by rw [show historyExponent m + 62 = historyExponent m + 2 + 60 by ring];exact hrare)
  refine hc.trans ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hH
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le he 6)
    (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_nat_mul,←Real.exp_add]
  push_cast
  ring_nf


end Board
end Gauge
end Critical.Shield.Method.Vary
end