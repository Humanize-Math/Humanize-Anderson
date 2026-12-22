import Critical.TangentDuoSpinPaired
import Critical.TangentDuoSpinTariff
import Critical.AnnulusFreePointSquare
import Critical.AnnulusFreeTwinFields

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinUntiltInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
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
local instance duoSpinUntiltSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinUntiltBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i


local notation "S₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "M₀" => Real.exp ((historyExponent m+18)*A)

variable {j : ℕ} {Y : ℝ}

local notation "ℓ₀" => D₀*Real.log A
local notation "p₀" => s.flat_shot b.grid i

theorem spin_unshifted_tail {Y : ℝ} (hh : b.SpinSharp i X Y) :
    Capped (ν₀) 256 (fun z => b.spinDirection i X z + ((p₀).expected h (r₀) X))
      ((4/β^2 / (b.front i).S)*(6*Y)) := by
  let v := (forward (r₀) w.2.1.2.1 X)
  let a := b.front i
  let Z := fun z => ((s.flat_shot b.grid i)).forwardMap h (r₀) z X
  let F := b.spinEarlier i X
  let G := h.safe ((level) i)
  let D := 4/β^2 / a.S
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have hs : a.S ≤ 1 := h.observation_time ((s.flat_shot b.grid i)).bound ((s.flat_shot b.grid i)).arc
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hv' : 0 ≤ kineticCost s*‖v‖ := mul_nonneg (kineticCost_nn s) (norm_nonneg _)
  have hy : 0 ≤ Y := hv'.trans hh.kinetic
  have hK : kineticCost s*‖kinetic v.2.1‖ ≤ Y :=
    (mul_le_mul_of_nonneg_left hv (kineticCost_nn s)).trans hh.kinetic
  have hF : Capped ν₀ 256 F (D*(3*Y)) := by
    have hf : Capped ν₀ 256 F (D*(Y+(Y+Y))) := by
      refine (hh.tangent.sub hh.motion (by decide)).affine (by decide) hy hd ?_
      filter_upwards with z
      have he : h.correctedJet ((b.terminalMotion i X).response ((level) i)) ((Shot.factor A (r₀) w.2.1.2.1 X))
          ((level) i) v z = h.tangentJet ((level) i) z v - b.spinU i X z := by
        unfold Room.correctedJet spinU
        rw [← IsScalarTower.algebraMap_smul ℂ ((Shot.factor A (r₀) w.2.1.2.1 X))]
        rfl
      unfold F spinEarlier earlierMark earlierJet
      rw [he]
      refine (Reading.sandwich_budget a z hs (h.bounded ((s.flat_shot b.grid i)).bound (restore W z))
        v.2.1 _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add hK le_rfl) hd
    exact hf.mono (mul_le_mul_of_nonneg_left (by linarith only) hd)
  have hZ₀ : Capped ν₀ 256 Z (D*(Y+Y)) := by
    refine hh.tangent.affine (by decide) hy hd ?_
    filter_upwards with z
    refine (Reading.sandwich_budget a z hs (h.bounded ((s.flat_shot b.grid i)).bound (restore W z))
      v.2.1 (h.tangentJet ((level) i) z v)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add hK le_rfl) hd
  have hZ : Capped ν₀ 256 (Gᶜ.indicator Z) (D*(3*Y)) := by
    refine (hZ₀.mono (mul_le_mul_of_nonneg_left (by linarith only [hy]) hd)).major ?_
    filter_upwards with z
    change ‖Gᶜ.indicator Z z‖ ≤ ‖Z z‖
    by_cases hz : z ∈ Gᶜ
    · rw [indicator_of_mem hz]
    rw [indicator_of_not_mem hz,norm_zero]
    exact norm_nonneg _
  have hu : (fun z => b.spinDirection i X z + ((p₀).expected h (r₀) X)) =
      fun z => F z - Gᶜ.indicator Z z := by
    funext z
    let U := turnArm a z (b.spinU i X z)
    have h₁ : F z = Z z + U := (b.full_row i X ((p₀)) z).symm
    rw [h₁]
    change (G.indicator Z z - ((p₀)).expected h (r₀) X + U) +
      ((p₀)).expected h (r₀) X = _
    by_cases hz : z ∈ G
    · rw [indicator_of_mem hz,indicator_of_not_mem (show z ∉ Gᶜ from fun h => h hz)]
      abel
    rw [indicator_of_not_mem hz,indicator_of_mem (show z ∈ Gᶜ from hz)]
    abel
  rw [hu]
  refine (hF.sub hZ (by decide)).mono ?_
  unfold D a
  exact le_of_eq (by ring)

theorem spin_point_charge (hi : i < endIndex)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (p : Atom)
    (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ cellPrice A D₀ * ‖Reading.report (b.front i).positive T p‖)
    (hL' : ∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(b.front i).S*‖T‖)
    (ht : θ ≤ 1/100000000) (hq : Shortage A θ D₀) (hH : 0 ≤ H)
    (hr : b.SpinNear hi X H)
    (h₁ : dist p.1 (tile t j) ≤ 3/2*((ℓ₀)*b.grid.scale i))
    (h₂ : dist p.2 (tile t j) ≤ 3/2*((ℓ₀)*b.grid.scale i))
    (hb : SpinBudget (h:=h))
    {Y T : ℝ} (hh : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T))
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ A^(-1/7:ℝ)*H) :
    let F := fun z => L (b.spinDirection i X z)
    let G := (ν₀)[F | b.spinLocal hi t j]
    Bound ν₀ 128 G (2*(cellPrice A D₀ * (load₀).D i X + A^(-1/7:ℝ)*H)) ∧
      Bound ν₀ 128 (fun z => F z - G z) (3*(A^(-1/7:ℝ)*H)) := by
  intro F G
  let S := h.safe ((level) i)
  have hz : MeasurableSet S := h.safe_meas (p₀).bound
  have hw := (measureReal_mono (Set.compl_subset_compl.mpr (b.safe i))).trans hp
  have hD₀ : 0 ≤ (load₀).D i X := ENNReal.toReal_nonneg
  have hD := ((b.observedDepth_iff i X (p₀) rfl hD₀).mp (show b.observedDepth i X (p₀) ≤
    (load₀).D i X from le_rfl)) p
  have ha := (b.front i).positive
  have hβ := q.beta
  have hK := Shot.readingCost_pos (ℓ₀)
  have hY : 0 ≤ Y := (mul_nonneg (kineticCost_nn s) (norm_nonneg _)).trans hh.kinetic
  have hdir := b.spin_direction_zero hi.le X hb L
  let D := 6*(Shot.readingCost (ℓ₀)*(4/β^2))*Y
  let m₁ := (p₀).expected h (r₀) X
  have hF : Bound ν₀ 256 (fun z => F z + L m₁) D := by
    refine (((b.spin_unshifted_tail hh).weighted (mul_nonneg hK ha.le) ?_).bound
      (hdir.1.aestronglyMeasurable.add aestronglyMeasurable_const)).mono ?_
    · filter_upwards with z
      simp only [Pi.add_apply, ← map_add]
      exact hL' _
    exact le_of_eq (by unfold D;field_simp;ring)
  have hD' : (D+D)*Real.exp (-T) ≤ A^(-1/7:ℝ)*H := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hcost
    unfold D
    linarith only [mul_nonneg (mul_nonneg hK (show 0 ≤ 4/β^2 by positivity)) hY]
  have hK' : 0 ≤ cellPrice A D₀ := by unfold cellPrice; positivity
  refine Twin.conditional_row (b.spin_local_le hi t j) hdir.1 hdir.2 hF hz hw hD' ?_ ?_
  · refine hD.weighted hK' ?_
    filter_upwards [ae_restrict_mem hz] with z h
    unfold F
    rw [b.spin_direction_on i X z h,map_sub,sub_add_cancel]
    exact hL _
  have hn := s.pos
  have hsmall : cellPrice A D₀ ≤ FreeSum.allowance A θ := by linarith only [hq.cash,hK']
  have hc : cellPrice A D₀ * (A^(-1/6:ℝ)*H) ≤ A^(-1/7:ℝ)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hsmall
      (by positivity : 0 ≤ A^(-1/6:ℝ))).trans ?_) hH
    rw [FreeSum.allowance,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hq.large (by linarith only [ht])
  refine Capped.mono ((hr t j p h₁ h₂).weighted hK' ?_) hc
  filter_upwards [ae_restrict_mem (hz.prod hz)] with z hz
  unfold F
  rw [b.spin_direction_on i X z.1 hz.1,b.spin_direction_on i X z.2 hz.2,
    ← map_sub,sub_sub_sub_cancel_right]
  refine (hL _).trans_eq ?_
  simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
