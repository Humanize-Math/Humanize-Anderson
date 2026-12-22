import Critical.TangentDuoSpinScan
import Critical.TangentDuoSpinLocal
import Critical.AnnulusFreePrimitiveShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinAlignInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinAlignSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinAlignBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even


variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem aligned_tube (hj : j < endIndex)
    {t u : UnitTorus} {i k : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)} (hx : tile u k = tile t i + x) :
    let S := ((pairs₀) (j+1)).stencil ((last))
    Align (S.region (b.spinTag hj i) t) (S.region (b.spinTag hj k) u)
      (shiftBundle ((last)+1) x) := by
  let T := (pairs₀) (j+1)
  let p := b.spinTag hj i
  have hw := T.width p
  intro _ a
  have hv := shift_tube (n:=(last)) (T.level p) (tile t i) x hw a
  rw [← hx] at hv
  exact hv

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shifted_basis (hj : j < endIndex) {t u : UnitTorus} {i k : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)}
    (hx : tile u k = tile t i + x) :
    shiftBundle ((last)+1) x (b.spinBasis hj t i) = b.spinBasis hj u k := by
  letI := b.turn_pos hj
  have ho : (0:ℝ) < (b.grid.cells ⟨j,hj⟩) := by exact_mod_cast NeZero.pos ((b.grid.cells ⟨j,hj⟩))
  change shiftBundle _ x (Cylindrical.Local.test ((last)) (tile t i) ((b.grid.cells ⟨j,hj⟩):ℝ)⁻¹) =
    Cylindrical.Local.test ((last)) (tile u k) ((b.grid.cells ⟨j,hj⟩):ℝ)⁻¹
  rw [hx]
  exact translated_basis _ _ _ (inv_pos.mpr ho) (inv_le_one_of_one_le₀ (by
    exact_mod_cast NeZero.pos ((b.grid.cells ⟨j,hj⟩))))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shifted_noise (hj : j < endIndex) {t u : UnitTorus} {i k : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)}
    (hx : tile u k = tile t i + x) :
    ∀ᵐ z ∂π.law, b.spinNoise hj t i z.1 = b.spinNoise hj u k z.2 := by
  have hh := π.shifted_sample (b.spinBasis hj t i)
  rw [b.shifted_basis hj hx] at hh
  exact hh

variable {b π}

theorem SpinMoves.shift_values (hm : MovingProbes m) (hc : h.FrozenMatch)
    (hs : b.ShiftSafe π) {hj : j < endIndex} (hu : b.SpinMoves π j X)
    {t u : UnitTorus} {i k : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)} (hx : tile u k = tile t i + x) :
    ∀ᵐ z ∂π.law, b.spinValue hj X t i z.1 = b.spinValue hj X u k z.2 := by
  let a₀ := b.terminalWalk X (j+1) j
  have hi (y : UnitTorus) : Integrable (a₀.read y) (ν₀) := by
    have hh : Measurable (a₀.read y) := a₀.measured.comp (measurable_const.prodMk measurable_id)
    exact (integrable_const (μ:=ν₀) (Real.exp (10*A))).mono' hh.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact a₀.bound _ _)
  have he : a₀.read (tile t i) ∘ Prod.fst =ᵐ[π.law] a₀.read (tile u k) ∘ Prod.snd := by
    filter_upwards [hu.shift_scan hm hc hs] with z hz
    rw [Function.comp_apply,Function.comp_apply,hx]
    exact (hz _).symm
  have hn : (∫ z, a₀.read (tile t i) z ∂ν₀) = ∫ z, a₀.read (tile u k) z ∂ν₀ := by
    have ha {a : (ℕ → Ω) × (ℕ → Ω) → ℕ → Ω} (ha : MeasurePreserving a π.law (ν₀))
        (y : UnitTorus) : (∫ z, a₀.read y (a z) ∂π.law) = ∫ z, a₀.read y z ∂ν₀ := by
      rw [← integral_map ha.measurable.aemeasurable (show AEStronglyMeasurable (a₀.read y)
        (π.law.map a) by rw [ha.map_eq];exact (hi y).aestronglyMeasurable),ha.map_eq]
    rw [← ha π.left,← ha π.right]
    exact integral_congr_ae he
  have h₁ := π.tape_cond (h.channels ((last))) (b.aligned_tube hj hx)
    (hi (tile t i)) (hi (tile u k)) he
  filter_upwards [h₁, π.left.quasiMeasurePreserving.ae (b.spin_conditional hj X t i),
    π.right.quasiMeasurePreserving.ae (b.spin_conditional hj X u k)] with z hz hl hr
  exact hl.trans ((congrArg₂ (·-·) hz hn).trans hr.symm)

theorem SpinMoves.shift_primitive (hm : MovingProbes m) (hc : h.FrozenMatch)
    (hs : b.ShiftSafe π) {hj : j < endIndex} (hu : b.SpinMoves π j X)
    {t u : UnitTorus} {i k : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)} (hx : tile u k = tile t i + x) :
    ∀ᵐ z ∂π.law, shiftBundle ((last)+1) x (b.spinGradient hj X t i z.1) =
      b.spinGradient hj X u k z.2 := by
  let S := ((pairs₀) (j+1)).stencil ((last))
  let a := (b.terminalMotion (j+1) X).measures
  let V := a.realize W S
  let p := b.spinTag hj i
  let q := b.spinTag hj k
  have hf : Measurable (a.F W S p t) :=
    (a.measured_F W S p).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (a.F W S q u) :=
    (a.measured_F W S q).comp (measurable_const.prodMk measurable_id)
  have he : ∀ᵐ z ∂π.law, a.F W S p t (Raw.localField W (h.channels ((last)))
      (S.region p t) z.1) = a.F W S q u (Raw.localField W (h.channels ((last)))
      (S.region q u) z.2) := by
    filter_upwards [hu.shift_values (hj:=hj) hm hc hs hx,
      π.left.quasiMeasurePreserving.ae (V.local_test p t),
      π.right.quasiMeasurePreserving.ae (V.local_test q u)] with z hz h₁ h₂
    exact h₁.symm.trans (hz.trans h₂)
  filter_upwards [π.primitive_shift (b.aligned_tube hj hx) hf hg
      (a.price W S p t).1 (a.price W S q u).1 he,π.left.quasiMeasurePreserving.ae (V.identity p t),
    π.right.quasiMeasurePreserving.ae (V.identity q u)] with z hz h₁ h₂
  exact (congrArg (shiftBundle ((last)+1) x) h₁).trans (hz.trans h₂.symm)


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
