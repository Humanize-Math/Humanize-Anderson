import Critical.TangentDuoCoupled
import Critical.AnnulusPointPass
import Critical.TransitFlatResidue

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoIncrementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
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

def terminalSignal (i : ℕ) := (s.flat_shot b.grid i).pairedSymbol h b.room (r₀)

def terminalIncrement (i : ℕ) (X : Column) :=
  b.terminalSignal (i+1) X - b.terminalSignal i X

def terminalCharge (i : ℕ) (X : Column) :=
  |b.terminalRows.m i X|+‖b.terminalRows.z i X‖+b.terminalRows.F i X

def terminalEntry (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :=
  (s.flat_shot b.grid i).blockEntry h (r₀) X
    (b.terminalValue i X (b.terminalWalk X i) ((level) i)) x

def terminalCentered (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :=
  b.terminalEntry i X x - fun _ => (s.flat_shot b.grid i).centerValue h (r₀) X x

def terminalPrice (i : ℕ) (X : Column) (g H : ℝ) :=
  (A^θ)^(1/8:ℝ)*((A^θ)⁻¹*b.terminalRows.D i X + |b.terminalRows.b i X|/g) +
    A^(1/5000:ℝ)*A^(-1/8:ℝ)*H/2

structure TerminalStep (i : ℕ) (X : Column) (g H : ℝ) : Prop where
  scalar : Real.exp (b.grid.atTime i)^2 * |b.terminalIncrement i X 0| ≤ A^(1/5000:ℝ)*g*H
  projected : Fourth.Estimate (b.terminalIncrement i X)
    (Real.exp (b.grid.atTime (i+1))^2 * (A^(1/5000:ℝ)*g*H))
  centered : ∀ x, eLpNorm (b.terminalCentered (i+1) X x) 128
    ((ν₀).restrict (h.safe ((level) (i+1)))) ≤ ENNReal.ofReal (b.terminalPrice i X g H)

theorem terminal_signal_mass (i : ℕ) (X : Column) :
    b.terminalRows.m i X = Real.exp (b.grid.atTime i)^2 * b.terminalSignal i X 0 := by
  change (s.flat_shot b.grid i).massRow h b.room (r₀) X = _
  rw [Shot.massRow_eq,terminalSignal,Shot.symbol_zero]
  change Real.exp (- -b.grid.atTime i)^2 * _ = _
  rw [neg_neg]

theorem terminal_signal_matrix (i : ℕ) (X : Column) :
    b.terminalRows.z i X = Tangent.Match.project (b.terminalSignal i X) := by
  rw [terminalSignal,Shot.symbol_project]
  rfl

theorem terminal_signal_fourth (i : ℕ) (X : Column) :
    b.terminalRows.F i X = Fourth.limit (Real.exp (b.grid.atTime i)^2) (b.terminalSignal i X) := rfl

theorem terminal_signal_valid (i : ℕ) (X : Column) :
    Fourth.Estimate (b.terminalSignal i X)
      (Real.exp (b.grid.atTime i)^2*b.terminalRows.F i X) := by
  let p := s.flat_shot b.grid i
  have he := (b.grid.interval i).2.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le)
  have hu : (h.contact p.bound p.arc).S ≤ 1 := under he
  rw [b.terminal_signal_fourth,Fourth.limit,mul_div_cancel₀ _ (sq_pos_of_pos (Real.exp_pos _)).ne']
  exact p.paired_estimate h b.room (r₀) X hu

theorem terminal_center_price (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :
    ‖(s.flat_shot b.grid i).centerValue h (r₀) X x‖ ≤ Reading.charge * b.terminalCharge i X := by
  let p := s.flat_shot b.grid i
  have he := (b.grid.interval i).2.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le)
  have hu : (h.contact p.bound p.arc).S ≤ 1 := under he
  have hr : (h.contact p.bound p.arc).S = Real.exp (b.grid.atTime i)^2 := by
    change Real.exp (- -b.grid.atTime i)^2 = _
    rw [neg_neg]
  have hx := p.center_bound h b.room (r₀) X hu x
  dsimp only at hx
  rw [hr] at hx
  rw [terminalCharge,b.terminal_signal_mass,b.terminal_signal_matrix,b.terminal_signal_fourth]
  exact hx

theorem terminal_centered_meas (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :
    AEStronglyMeasurable (b.terminalCentered i X x) ((ν₀).restrict (h.safe ((level) i))) := by
  let p := s.flat_shot b.grid i
  let c := h.contact p.bound p.arc
  have hu := b.terminalValue_mem i X (b.terminalWalk X i) p.bound
  have hh := p.blockRow_mem h (a:=(r₀)) (X:=X) b.room (by decide : (128:ℕ) ≠ 0)
    (U:=b.terminalValue i X (b.terminalWalk X i) ((level) i)) (by rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num]; exact hu)
  let f (Z : UnitTorusOperator) := Reading.report c.positive Z x
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact (hf.comp_aestronglyMeasurable hh.1).sub aestronglyMeasurable_const

theorem terminal_charge_residue (i : ℕ) (X : Column) {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ x, eLpNorm (b.terminalCentered i X x) 128
      ((ν₀).restrict (h.safe ((level) i))) ≤ ENNReal.ofReal D) :
    b.terminalRows.D i X ≤ D + Reading.charge * b.terminalCharge i X := by
  have hh : 0 ≤ b.terminalCharge i X :=
    add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (b.terminal_F_nonneg i X)
  have hm := mul_nonneg Reading.charge_nn hh
  change b.observedDepth i X (s.flat_shot b.grid i) ≤ _
  refine (ENNReal.toReal_le_of_le_ofReal (add_nonneg hd hm)) ?_
  rw [Shot.blockNorm,ENNReal.ofReal_add hd hm]
  apply iSup_le
  intro x
  let μ := (ν₀).restrict (h.safe ((level) i))
  let f (z : ℕ → Ω) := (s.flat_shot b.grid i).centerValue h (r₀) X x
  have hf : eLpNorm f 128 μ ≤ ENNReal.ofReal (Reading.charge*b.terminalCharge i X) := by
    refine (eLpNorm_mono_measure f Measure.restrict_le_self).trans ?_
    have hb : ∀ᵐ z ∂ν₀, ‖f z‖ ≤ Reading.charge * b.terminalCharge i X :=
      .of_forall fun _ => b.terminal_center_price i X x
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  change eLpNorm (b.terminalEntry i X x) 128 μ ≤ _
  rw [show b.terminalEntry i X x = b.terminalCentered i X x + f from (sub_add_cancel _ _).symm]
  exact (eLpNorm_add_le (b.terminal_centered_meas i X x) (show AEStronglyMeasurable f μ
    from aestronglyMeasurable_const) (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add (ht x) hf)

variable {b}

theorem TerminalStep.propagate (hr : b.TerminalStep i X g H)
    (hi : i < b.grid.part.count) (hc : 1 ≤ C) (h₀ : Reading.charge ≤ C)
    (hs : Reading.charge * g ≤ A^(-1/8:ℝ)/2) (hh : 0 ≤ H)
    (ha : Regime C A θ) (hg : 0 < g) (hq : g^2*A ≤ 64) :
    b.terminalRows.StationaryStep ((b.grid.geometry ha hg hq).budget ha.ready) X H i := by
  let p := (b.grid.geometry ha hg hq).budget ha.ready
  let T := b.terminalRows
  have he : p.d i = ((Real.exp (b.grid.atTime (i+1))/Real.exp (b.grid.atTime i))^2)⁻¹ := rfl
  have hD : 0 ≤ T.D i X := ENNReal.toReal_nonneg
  have hF : 0 ≤ T.F i X := b.terminal_F_nonneg i X
  have hf : T.F (i+1) X ≤ p.d i*T.F i X + p.a*p.g*H := by
    have hu := (b.terminal_signal_valid i X).transport (g:=b.terminalSignal (i+1) X)
      (sq_pos_of_pos (Real.exp_pos (b.grid.atTime i)))
      (sq_pos_of_pos (Real.exp_pos (b.grid.atTime (i+1)))) hr.projected
    rw [← div_pow,← inv_div,inv_pow] at hu
    unfold T
    rw [b.terminal_signal_fourth,b.terminal_signal_fourth,he]
    exact hu
  have hz : 0 ≤ b.terminalPrice i X g H := by
    change 0 ≤ p.R*(p.b*T.D i X + |T.b i X|/p.g) + p.a*p.ζ*H/2
    exact add_nonneg (mul_nonneg p.loss (add_nonneg (mul_nonneg p.step hD)
      (div_nonneg (abs_nonneg _) p.coupling.le)))
      (div_nonneg (mul_nonneg (mul_nonneg p.factor p.seed) hh) (by norm_num))
  constructor
  · have hu := hr.scalar
    have hx := Real.exp_pos (b.grid.atTime i)
    have hy := Real.exp_pos (b.grid.atTime (i+1))
    change |T.m i X - p.d i*T.m (i+1) X| ≤ p.a*p.g*H
    unfold T
    rw [b.terminal_signal_mass,b.terminal_signal_mass,he]
    rw [terminalIncrement,Pi.sub_apply,abs_sub_comm,← abs_of_nonneg (sq_nonneg (Real.exp (b.grid.atTime i))),
      ← abs_mul,mul_sub] at hu
    rw [show ((Real.exp (b.grid.atTime (i+1))/Real.exp (b.grid.atTime i))^2)⁻¹ *
        (Real.exp (b.grid.atTime (i+1))^2 * b.terminalSignal (i+1) X 0) =
      Real.exp (b.grid.atTime i)^2 * b.terminalSignal (i+1) X 0 by field_simp;ring]
    exact hu
  · exact hf.trans (add_le_add (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (p.scale i hi).1 hc) hF) le_rfl)
  have hd := b.terminal_charge_residue (i+1) X hz hr.centered
  have hf' : b.terminalCharge (i+1) X ≤
      |T.m (i+1) X|+‖T.z (i+1) X‖+p.d i*T.F i X + p.a*p.g*H :=
    (add_le_add le_rfl hf).trans_eq (add_assoc _ _ _).symm
  have hs' : Reading.charge*p.g ≤ p.ζ/2 := hs
  have hu : Reading.charge * b.terminalCharge (i+1) X ≤
      p.C*(|T.m (i+1) X|+‖T.z (i+1) X‖+p.d i*T.F i X) + p.a*p.ζ*H/2 := by
    refine (mul_le_mul_of_nonneg_left hf' Reading.charge_nn).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right h₀
      (add_nonneg (by positivity) (mul_nonneg (p.scale i hi).1 hF))) ?_
    exact (le_of_eq (by ring : Reading.charge * (p.a*p.g*H) = Reading.charge*p.g*(p.a*H))).trans
      ((mul_le_mul_of_nonneg_right hs' (mul_nonneg p.factor hh)).trans_eq (by ring))
  change T.D (i+1) X ≤ p.R*(p.b*T.D i X + |T.b i X|/p.g) +
      p.C*(|T.m (i+1) X|+‖T.z (i+1) X‖+p.d i*T.F i X) + p.a*p.ζ*H
  refine hd.trans ((add_le_add le_rfl hu).trans_eq ?_)
  change p.R*(p.b*T.D i X + |T.b i X|/p.g) + p.a*p.ζ*H/2 + _ = _
  ring

end FlatBoard

end Gauge
end Critical.Shield.Method.Vary
