import Critical.AnnulusFreeGapForms
import Critical.AnnulusFreeRareDouble

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapRefreshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000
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
local instance freeGapRefreshSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapRefreshBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even
local notation "rad" => b.grid.scale i
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance freeGapRefreshVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

private theorem gap_delta {α : Type} [MeasurableSpace α] {μ : Measure α}
    {ν : Measure (α × α)} {S : Set α} (hs : MeasurableSet S)
    (h₁ : MeasurePreserving Prod.fst ν μ) (h₂ : MeasurePreserving Prod.snd ν μ)
    {Y : α → Op} (hy : AEStronglyMeasurable Y (μ.restrict S)) :
    AEStronglyMeasurable (fun z => Y z.1 - Y z.2) (ν.restrict (S ×ˢ S)) := by
  refine ⟨fun z => hy.mk Y z.1-hy.mk Y z.2,
    ((hy.stronglyMeasurable_mk.comp_measurable measurable_fst).sub
      (hy.stronglyMeasurable_mk.comp_measurable measurable_snd)),?_⟩
  have he := (ae_restrict_iff' hs).mp hy.ae_eq_mk
  apply (ae_restrict_iff' (hs.prod hs)).mpr
  filter_upwards [h₁.quasiMeasurePreserving.ae he,h₂.quasiMeasurePreserving.ae he] with z hz hz' hu
  exact congrArg₂ (·-·) (hz hu.1) (hz' hu.2)



theorem gap_refresh (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) {δ : ℝ} (hd : 0 ≤ δ)
    (U₀ : Set UnitTorus)
    (hs : let S := h.safe ((level) i)
          let ν := (Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)
          ∀ p : Atom, dist p.1 (tile t j) < (1/(b.grid.cells ⟨i,hi⟩:ℝ))/2 →
            Capped ν 2 (fun z =>
              Reading.report (b.front i).positive (b.spinEarlier i X z.1) p -
                Reading.report (b.front i).positive (b.spinEarlier i X z.2) p) δ) :
    let S := h.safe ((level) i)
    let L := b.gapStrip hi hl hu t j
    Capped ((Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)) 2 (fun z =>
      L (b.spinDirection i X z.1) - L (b.spinDirection i X z.2)) δ := by
  intro S L
  let ν := (Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)
  let Y := b.spinEarlier i X
  let U := View.stripe ((1/(b.grid.cells ⟨i,hi⟩:ℝ))) (tile t j)
  let σ := s.flat_shot b.grid i
  let Z := fun z : (ℕ → Ω) × (ℕ → Ω) => Y z.1-Y z.2
  have hZ : AEStronglyMeasurable Z ν := gap_delta
    (h.safe_meas σ.bound) (Twin.first _ _) (Twin.second _ _) (b.earlier_measured i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) σ)
  let T := hZ.mk Z
  let F (v : Atom) z := (σ.cubeEntry h (T z) v).re
  have hme (v : Atom) : Measurable (F v) := by
    have hc : Continuous (fun V => (σ.cubeEntry h V v).re) := by
      unfold Shot.cubeEntry physicalHeatSmoothedKernel; fun_prop
    exact (hc.comp_stronglyMeasurable hZ.stronglyMeasurable_mk).measurable
  have hF : Measurable (Function.uncurry F) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · intro z
      exact Complex.continuous_re.comp (continuous_const.mul
        (continuous_physicalHeatSmoothedKernel (Shot.warm_pos (b.front i).positive) (T z)))
    · exact hme
  have hud : ∀ v ∈ U, Bound ν 2 (F v) δ := by
    intro v hv
    have he : Capped ν 2 (F v) δ := by
      refine (hs v hv.1).major ?_
      filter_upwards [hZ.ae_eq_mk] with z hz
      have hx : σ.cubeEntry h (T z) v =
          Reading.report (b.front i).positive (Y z.1) v -
            Reading.report (b.front i).positive (Y z.2) v := by
        change σ.cubeEntry h (hZ.mk Z z) v = _
        rw [← hz]
        change σ.cubeEntry h (Y z.1-Y z.2) v = σ.cubeEntry h (Y z.1) v -
          σ.cubeEntry h (Y z.2) v
        simp only [Shot.cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
          inner_sub_right,mul_sub]
      unfold F
      rw [hx,Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    exact he.bound (hme v).aestronglyMeasurable

  have hU : MeasurableSet U := measurableSet_ball.prod MeasurableSet.univ
  have hg := second_scaled (ν:=π₀) (Y:=F) (B:=δ) hU hF hd (by
    intro v hv
    refine ((hud v hv).scale ((π₀).real U)).mono ?_
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left hd ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))
  refine hg.capped.major ?_
  have hS : MeasurableSet S := h.safe_meas σ.bound
  filter_upwards [hZ.ae_eq_mk,ae_restrict_mem (hS.prod hS)] with z hz hm
  rw [b.spin_direction_on i X _ hm.1,b.spin_direction_on i X _ hm.2,← map_sub,
    sub_sub_sub_cancel_right]
  change ‖L (Z z)‖ ≤ ‖∫ p in U, F p z ∂π₀‖
  rw [hz,b.gapStrip_apply]
  exact le_rfl


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
