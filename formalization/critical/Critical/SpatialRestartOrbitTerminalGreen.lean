import Critical.SpatialRestartGreenLive
import Critical.TransitArcGreenImage
import Critical.TangentDuoRouteTerm
import Critical.SpatialRestartOrbitFrostSupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalGreenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def front (i : ℕ) :=
  let p := s.flat_shot b.grid i
  h.contact p.bound p.arc

def afterTurn (i : ℕ) (X : Column) :=
  b.earlierMark (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (s.flat_shot b.grid i)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem front_time (i : ℕ) : (b.front i).S = Real.exp (2*b.grid.atTime i) :=
  by rw [two_mul,Real.exp_add,←sq]; exact h.true_arc_time (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem front_ratio (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) :
    4*(b.front i).S ≤ (b.front (i+1)).S ∧
    (b.front (i+1)).S/(b.front i).S ≤ A^(1/10000:ℝ) := by
  have hp := s.pos
  have hn : 0 ≤ Real.log A := Real.log_nonneg (by linarith only [s.large])
  have hw : b.grid.atTime (i+1) - b.grid.atTime i ∈ Set.Icc (θ*Real.log A) (θ*Real.log A+1) := by
    rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left (show i+1 ≤ endIndex from hi),min_eq_left hi.le]
    exact b.grid.part.widths i hi
  rw [b.front_time,b.front_time,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub,Real.rpow_def_of_pos hp]
  constructor
  · have hh : 4 ≤ Real.exp (1+1) := by
      rw [Real.exp_add]
      nlinarith only [Real.add_one_le_exp 1]
    exact hh.trans (Real.exp_le_exp.mpr (by linarith only [hw.1,hl]))
  exact Real.exp_le_exp.mpr (by linarith only [hw.2,hl,hn,mul_le_mul_of_nonneg_right hu hn])

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem front_slender (hi : i ≤ endIndex) (hA : 8 ≤ β*A) :
    Alarm.Thermal.Slender (-(b.front i).s) := by
  change Alarm.Thermal.Slender (- -b.grid.atTime i)
  rw [neg_neg]
  have hu : b.grid.atTime i ≤ -8 := (b.grid.ordered hi).trans (by rw [b.grid.last]; linarith only [hA])
  refine ⟨Real.exp_le_one_iff.mpr (hu.trans (by norm_num)),?_⟩
  have hh : 2*Real.pi ≤ Real.exp (-b.grid.atTime i) :=
    le_trans (by linarith only [hu,Real.pi_le_four]) (Real.add_one_le_exp _)
  rw [Real.exp_neg] at hh
  exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')

theorem turn_meas (i : ℕ) (X : Column) :
    AEStronglyMeasurable (b.afterTurn i X) ((ν₀).restrict (h.safe ((level) (i+1)))) := by
  exact (b.earlier_measured (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (s.flat_shot b.grid i)).mono_measure
    (Measure.restrict_mono (h.heat_safe (b.terminal_levels (Nat.le_succ i))) le_rfl)

local instance terminalGreenSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

private theorem turn_continuous (c : ℂ) (u v : UnitTorusL2) :
    Continuous (fun p : Op × UnitTorusL2 × UnitTorusL2 =>
      c * (⟪p.2.1-u,p.1 p.2.2⟫_ℂ + ⟪u,p.1 (p.2.2-v)⟫_ℂ)) := by
  fun_prop

open Reading in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem turn_drift_meas (a b : Contact (ℕ → Ω) β) (x : Atom)
    {μ : Measure (ℕ → Ω)} {T : (ℕ → Ω) → Op} (ht : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun z => Reading.drift a b z (T z) x) μ := by
  let f (p : Op × UnitTorusL2 × UnitTorusL2) :=
    ((a.S^3 * (b.base / a.base)^2:ℝ):ℂ) * (
     ⟪p.2.1 - bridge a b (Reading.pulse a x.1),p.1 p.2.2⟫_ℂ +
     ⟪bridge a b (Reading.pulse a x.1),p.1 (p.2.2 - bridge a b (Reading.pulse a x.2))⟫_ℂ)
  have hf : Continuous f := turn_continuous _ _ _
  have he := hf.comp_aestronglyMeasurable (ht.prodMk
    ((returned_meas a b (Reading.pulse a x.1)).prodMk
      (returned_meas a b (Reading.pulse a x.2))).aestronglyMeasurable)
  simp only [f, Function.comp_def, Reading.drift, Reading.slip] at he ⊢
  with_reducible exact he

theorem transfer_meas (i : ℕ) (X : Column) (x : Atom) :
    AEStronglyMeasurable (b.transferRow i X x) ((ν₀).restrict (h.safe ((level) (i+1)))) :=
  turn_drift_meas (b.front (i+1)) (b.front i) x (b.turn_meas i X)

theorem turn_image (i : ℕ) (X : Column) (x : Atom) (z : ℕ → Ω) :
    Green.image (b.front (i+1)) (b.front i) z (b.afterTurn i X z) x =
    b.terminalEntry (i+1) X x z + b.insertionRow i X x z := by
  let V := b.earlierJet (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) (i+1)) z
  let U := b.earlierJet (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i) z
  have he : b.terminalEntry (i+1) X x z = Reading.report (b.front (i+1)).positive
      (Shot.sandwich (b.front (i+1)) z (forward (r₀) w.2.1.2.1 X).2.1 V) x :=
    congrArg (fun T => Reading.report (b.front (i+1)).positive T x)
      (b.full_row (i+1) X (s.flat_shot b.grid (i+1)) z)
  rw [he]
  exact Green.image_restart (a:=b.front (i+1)) (b:=b.front i) rfl z (forward (r₀) w.2.1.2.1 X).2.1 V U x

def turnReport (i : ℕ) (X : Column) (x : Atom) (z : ℕ → Ω) :=
  Reading.report (b.front i).positive (b.afterTurn i X z) x

theorem turn_report_meas (i : ℕ) (X : Column) (x : Atom) :
    AEStronglyMeasurable (b.turnReport i X x) ((ν₀).restrict (h.safe ((level) (i+1)))) := by
  let f (T : Op) := Reading.report (b.front i).positive T x
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact hf.comp_aestronglyMeasurable (b.turn_meas i X)

theorem turn_image_meas (i : ℕ) (X : Column) (x : Atom) :
    AEStronglyMeasurable (fun z => Green.image (b.front (i+1)) (b.front i) z
      (b.afterTurn i X z) x) ((ν₀).restrict (h.safe ((level) (i+1)))) := by
  let a := b.front (i+1)
  let c := b.front i
  let f (p : Op × UnitTorusL2 × UnitTorusL2) :=
    ((a.S^3:ℝ):ℂ) * ((((c.base/a.base)^2:ℝ):ℂ) * ⟪p.2.1,p.1 p.2.2⟫_ℂ)
  have hf : Continuous f := by unfold f; fun_prop
  have he := hf.comp_aestronglyMeasurable ((b.turn_meas i X).prodMk
    ((returned_meas a c (Reading.pulse a x.1)).prodMk
      (returned_meas a c (Reading.pulse a x.2))).aestronglyMeasurable)
  simp only [f, Function.comp_def, Green.image,a,c] at he ⊢
  with_reducible exact he

theorem terminal_blend (i : ℕ) (X : Column) (p : Atom) {H E T : ℝ} {S : Set (ℕ → Ω)}
    (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) (hA : 8 ≤ β*A)
    (g : Green.Scheme β heatCost) (hg : Green.Ready g A)
    (hH : 0 ≤ H) (hE : E ≤ 1) (hE₀ : 0 ≤ E) (he : E*T ≤ A^(-1/5:ℝ)*H)
    (hT : Bound ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (fun z => (b.front i).S*‖b.afterTurn i X z‖) T)
    (hf : ∀ u : Atom, Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (b.turnReport i X u) (A^(1/100:ℝ)*H))
    (hS : MeasurableSet S)
    (hq : ∀ᵐ z ∂((ν₀).restrict (h.safe ((level) (i+1)))).restrict Sᶜ, ∀ x∈({p.1,p.2}: Set UnitTorus),
      Green.Small (b.front (i+1)) (b.front i) z x (Real.exp (-(b.front (i+1)).s))
        g.κ g.L (A^(-1/3:ℝ)) E)
    (hr : ∀ u : Atom, Capped (((ν₀).restrict (h.safe ((level) (i+1)))).restrict S) 128 (b.turnReport i X u) (A^(-1/5:ℝ)*H))
    (hc : Capped (((ν₀).restrict (h.safe ((level) (i+1)))).restrict S) 128 (b.terminalEntry (i+1) X p) (A^(-1/5:ℝ)*H/2))
    (hj : Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (b.insertionRow i X p) (A^(-1/5:ℝ)*H/2)) :
    Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (b.transferRow i X p) (Board.reserve A H) := by
  let a := b.front (i+1)
  let u := b.front i
  have hm : a.a = u.a := rfl
  have hd : a.b.ref.D = u.b.ref.D :=
    a.principal.trans ((congrArg RealAxis.HeatSymbol.D hm).trans u.principal.symm)
  obtain ⟨hl',hu'⟩ := b.front_ratio hi hl hu
  let r := s.flat_shot b.grid (i+1)
  have hprep : ∀ z, Decay.Prepared (a.b.V z) (Real.exp (-a.s)) heatCost :=
    h.prior_prepared r.bound r.arc (Real.exp_pos _) rfl
  have him : Bound (((ν₀).restrict (h.safe ((level) (i+1)))).restrict S) 128 (fun z => Green.image a u z
      (b.afterTurn i X z) p) (A^(-1/5:ℝ)*H) := by
    refine Capped.bound ?_ ((b.turn_image_meas i X p).mono_measure Measure.restrict_le_self)
    rw [show (fun z => Green.image a u z (b.afterTurn i X z) p) =
      b.terminalEntry (i+1) X p + b.insertionRow i X p from funext (b.turn_image i X p)]
    exact (hc.add (hj.mono_measure Measure.restrict_le_self) (by decide)).mono (by linarith)
  have hres := Green.blended g h.cube (a:=a) (b:=u) rfl hd hm (b.front_slender hi hA) hl'
    hprep p (Real.rpow_nonneg s.pos.le _) hE hE₀ (b.turn_meas i X) (b.transfer_meas i X p)
    hT (fun y => (hf y).bound (b.turn_report_meas i X y)) hS hq
    (fun y => (hr y).bound ((b.turn_report_meas i X y).mono_measure Measure.restrict_le_self)) him
  exact (hres.mono (Green.budget g hg (div_nonneg a.positive.le u.positive.le) hu' hH he)).capped

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
