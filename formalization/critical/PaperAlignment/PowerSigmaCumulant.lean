import PaperAlignment.PowerOrderCumulant
import Critical.TangentDuoSpinCenter
import PaperAlignment.PowerSigmaGradient
import Critical.TangentFlowSpacePairBands
import Critical.AnnulusAccept

/-! Marked cumulants for the actual terminal motion on every earlier
observation face, including when a new annular motion has just been added. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orderedSigmaCumulantInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orderedSigmaCumulantSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orderedSigmaCumulantBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] Room.dual
local notation "load₀" => b.terminalRows

open Shot.MotionData

variable {ι : Type} [Fintype ι]

variable [HeatRatio]
open Shot
open scoped ENNReal

/-- Dimensionless physical point value and a supplied integrable initial
velocity. No moments of that velocity beyond the first one are needed. -/
def ratioSlot (a : Contact (ℕ → Ω) β) (p : Atom) (T : (ℕ → Ω) → ℂ) : Cubic.Slot (ℕ → Ω) :=
  ⟨fun z => ((a.S^3:ℝ):ℂ) *
    physicalHeatSmoothedKernel (show 0 < a.S*heatRatio by
      have ha := a.positive; have := heatRatio_pos; positivity) (a.field z) p,T⟩

private theorem slot_move (a : Contact (ℕ → Ω) β) (p : Atom) (T : (ℕ → Ω) → ℂ)
    (hT : Integrable T ν₀) (U : (ℕ → Ω) → Op) (c : ℂ) :
    Compensated (P:=P) U a.G c (ratioSlot a p T)
      (ratioSlot a p (fun z => T z - c*markedJumpRatio a z (U z) p)) := by
  let L : Op →L[ℝ] ℂ := (((a.S^3:ℝ):ℂ) •
    ((innerSL ℂ (ratioSource a p.1)).comp
      (ContinuousLinearMap.apply ℂ UnitTorusL2 (ratioSource a p.2)))).restrictScalars ℝ
  have he : (ratioSlot a p T).value = fun z => L (a.G z) + -L (a.a.shortGreen a.s) := by
    funext z
    rw [← sub_eq_add_neg,← map_sub]
    exact (marked_entry_eqRatio a z p).symm
  have hw := MotionData.Factor.linear L (-L (a.a.shortGreen a.s)) (Lens.Annular.model a).upper
  refine ⟨⟨?_,hT⟩,rfl,fun _ => L,?_,?_⟩
  · have hm : Measurable (ratioSlot a p T).value := by
      let v := physicalHeatVector (L:=1) (show 0 < a.S*heatRatio by
        have ha := a.positive; have := heatRatio_pos; positivity)
      have hc : Continuous (fun w : UnitTorusL2 => ⟪v p.1,w⟫_ℂ) := continuous_const.inner continuous_id
      exact measurable_const.mul (hc.measurable.comp (a.field_meas (v p.2)))
    obtain ⟨K,_,hk⟩ := hw.bound
    apply memLp_top_of_bound hm.aestronglyMeasurable K
    rw [he]
    exact .of_forall fun z => (hk z).1
  · rw [he]
    exact ⟨hw⟩
  intro z
  change T z - (T z - c * _) = c * _
  rw [sub_sub_cancel]
  apply congrArg (c * ·)
  change _ = ((a.S^3:ℝ):ℂ) *
    ⟪ratioSource a p.1,(-(a.G z*U z*a.G z)) (ratioSource a p.2)⟫_ℂ
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    inner_neg_right,← Shot.green_symm,marked_jump_eqRatio,mul_neg,neg_mul]

theorem preserved_ratio_cumulants (hb : SpinBudget (h:=h)) (k : ℕ) (X : Column) (p : s.Shot y)
    (hy : s.grid.firstFace y ≤ last) (J : ι → Atom) (T : ι → (ℕ → Ω) → ℂ)
    (hT : ∀ i, Integrable (T i) ν₀) (c : ℂ) :
    let a := h.contact p.bound p.arc
    let U := (b.terminalMotion k X).response (s.grid.firstFace y)
    let F i := ratioSlot a (J i) (T i)
    let V i := ratioSlot a (J i) (fun z => T i z - c*markedJumpRatio a z (U z) (J i))
    (∀ i, Cubic.avg ν₀ (F i).tangent = Cubic.avg ν₀ (V i).tangent) ∧
    Cubic.markedCumulant ν₀ F = Cubic.markedCumulant ν₀ V := by
  intro a U F V
  obtain ⟨e⟩ := (b.terminalMotion k X).swirls b.grid.fit.positive.le
  have hr : p.Transport h U := ((e.earlier hy).transports p hb).1
  obtain ⟨d,hd⟩ := hr
  let S := Compensated (P:=P) U a.G c
  have he : Cubic.PreservesSlots ν₀ S :=
    ⟨fun h => h.value,fun h => h.1,fun h => h.correct hd,fun h k => h.merge k⟩
  have ha : ∀ i, S (F i) (V i) := fun i => slot_move a (J i) (T i) (hT i) U c
  exact ⟨fun i => (he.correct (ha i)).2,he.marked ha⟩

/-- Adding the next motion preserves the tangent of the mean and the
sum of all one-slot insertions in every finite joint cumulant. -/
theorem T_onemotion_ratio_cumulants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀)
      {y : ℝ} (p : s.Shot y), s.grid.firstFace y ≤ s.grid.firstFace (-β*A) →
      ∀ (k : ℕ) (X : Column) (ι : Type) [Fintype ι] (J : ι → Atom)
        (T : ι → (ℕ → Ω) → ℂ), (∀ i, Integrable (T i) ν₀) → ∀ c : ℂ,
      let a := h.contact p.bound p.arc
      let U n := (b.terminalMotion n X).response (s.grid.firstFace y)
      let F n i := ratioSlot a (J i) (fun z => T i z - c*markedJumpRatio a z (U n z) (J i))
      (∀ i, Cubic.avg ν₀ (F k i).tangent = Cubic.avg ν₀ (F (k+1) i).tangent) ∧
      Cubic.markedCumulant ν₀ (F k) = Cubic.markedCumulant ν₀ (F (k+1)) := by
  filter_upwards [Room.coord_small (W:=W) (B:=B) φ m,eventually_ge_atTop (4*φ.radius)]
    with A hb hφ s x h θ D₀ b y p hy k X ι _ J T hT c
  have hε : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have h₀ := b.preserved_ratio_cumulants (hb h hε _) k X p hy J T hT c
  have h₁ := b.preserved_ratio_cumulants (hb h hε _) (k+1) X p hy J T hT c
  exact ⟨fun i => (h₀.1 i).symm.trans (h₁.1 i),h₀.2.symm.trans h₁.2⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

