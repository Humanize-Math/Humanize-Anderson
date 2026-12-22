import Critical.TangentDuoMaximum
import Critical.TransitFlatBoardLevel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBoardThermalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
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


variable {h : s.Room w} {Γ I : Type} [MeasurableSpace Γ]


variable [StandardBorelSpace Ω] [Nonempty Ω]



namespace FlatTape
local notation "Column" => Tangent.Match.Velocity MatrixData
variable (d : FlatTape h Γ I)

open TwoLoop.Return.Difference

open scoped ENNReal
/-- Keep the undamped fourth order seminorm at the initial face and use
the heat-weighted seminorm on each subsequent face. -/
def heatFourth (i : ℕ) (X : Column) :=
  Fourth.Thermal.limit (Fourth.Thermal.cut i (Real.exp (d.atTime i)^2))
    (Real.exp (d.atTime i)^2) (d.signal i X)

def heatBill : Bounds := { d.bill with F := d.heatFourth }

local notation "T" => d.rows d.heatBill

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem heat_fourth_nonneg (i : ℕ) (X : Column) : 0 ≤ d.heatFourth i X :=
  Fourth.Thermal.limit_nonnegative _ (sq_nonneg _) _

theorem heat_begins (hb : d.Begins d.bill) : d.Begins d.heatBill := by
  refine ⟨hb.radius,hb.quiet,Eq.trans ?_ hb.paired⟩
  ext X
  change d.heatFourth 0 X = (d.rows d.bill).F 0 X
  rw [heatFourth,Fourth.Thermal.cut,if_pos rfl,Fourth.Thermal.limit_zero,d.signal_fourth]

theorem heat_valid (i : ℕ) (hi : i ≤ d.plan.J) (X : Column) :
    Fourth.Thermal.Estimate (Fourth.Thermal.cut i (Real.exp (d.atTime i)^2))
      (d.signal i X) (Real.exp (d.atTime i)^2 * d.heatFourth i X) := by
  rw [heatFourth,Fourth.Thermal.limit,mul_div_cancel₀ _ (sq_pos_of_pos (Real.exp_pos _)).ne']
  exact (Fourth.Thermal.Estimate.heat (d.signal_valid X i hi)
    (Fourth.Thermal.cut_bounds i (sq_nonneg _)).1).sharp

def heatCharge (X : Column) (i : ℕ) :=
  |(d.rows d.bill).m i X|+‖(d.rows d.bill).z i X‖+d.heatFourth i X

theorem heat_diagonal_price (i : ℕ) (hi : i ≤ d.plan.J) (X : Column) (x : UnitTorus × UnitTorus) :
    ‖d.diagonal i X x‖ ≤ Reading.charge * d.heatCharge X i := by
  have hh : d.atTime i ≤ -β*A := (d.ordered (mem_Iic.mpr hi) (mem_Iic.mpr le_rfl) hi).trans_eq d.last
  have he : d.atTime i ≤ 0 := hh.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le)
  let p := d.shot i
  have hu : (h.contact p.bound p.arc).S ≤ 1 := under he
  have hr : (h.contact p.bound p.arc).S = Real.exp (d.atTime i)^2 := by
    change Real.exp (- -d.atTime i)^2 = _
    rw [neg_neg]
  have hb := Fourth.Thermal.cut_bounds i (sq_nonneg (Real.exp (d.atTime i)))
  have hx := Reading.projected_thermal h.cube (h.contact p.bound p.arc).positive hu
    hb.1 (hb.2.trans hr.ge) (p.paired_released h d.around d.start X) x
  rw [heatCharge,d.signal_mass,d.signal_matrix,heatFourth]
  unfold diagonal Shot.centerValue signal
  simpa only [hr,p] using hx

theorem heat_charge_residue (i : ℕ) (hi : i ≤ d.plan.J) (X : Column) {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ x, eLpNorm (d.residue i X x) 128 (d.pointLaw i) ≤ ENNReal.ofReal D) :
    (T).D i X ≤ D + Reading.charge * d.heatCharge X i := by
  have hh : 0 ≤ d.heatCharge X i :=
    add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (d.heat_fourth_nonneg i X)
  have hm := mul_nonneg Reading.charge_nn hh
  change (d.depth i X).toReal ≤ _
  refine (ENNReal.toReal_le_of_le_ofReal (add_nonneg hd hm)) ?_
  rw [depth,Shot.blockNorm,ENNReal.ofReal_add hd hm]
  apply iSup_le
  intro x
  let f (z : ℕ → Ω) := d.diagonal i X x
  have hf : eLpNorm f 128 (d.pointLaw i) ≤ ENNReal.ofReal (Reading.charge*d.heatCharge X i) := by
    refine (eLpNorm_mono_measure f Measure.restrict_le_self).trans ?_
    have hb : ∀ᵐ z ∂ν₀, ‖f z‖ ≤ Reading.charge * d.heatCharge X i :=
      .of_forall fun _ => d.heat_diagonal_price i hi X x
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  change eLpNorm (d.sampleEntry i X x) 128 (d.pointLaw i) ≤ _
  rw [show d.sampleEntry i X x = d.residue i X x + f from (sub_add_cancel _ _).symm]
  exact (eLpNorm_add_le (d.residue_meas i X x) (show AEStronglyMeasurable f (d.pointLaw i)
    from aestronglyMeasurable_const) (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add (ht x) hf)

structure RecordedStep (i : ℕ) (X : Column) (H : ℝ) : Prop where
  scalar : Real.exp (d.atTime i)^2 * |d.increment i X 0| ≤ d.plan.a*d.plan.g*H
  projected : Fourth.Thermal.Estimate (Real.exp (d.atTime (i+1))^2) (d.increment i X)
    (Real.exp (d.atTime (i+1))^2 * (d.plan.a*d.plan.g*H))
  centered : d.LocalMoment i X H

variable {d} {i : ℕ} {X : Column} {H : ℝ}

theorem RecordedStep.stationary (hd : d.RecordedStep i X H)
    (hi : i < d.plan.J) (hc₁ : 1 ≤ d.plan.C) (hc : Reading.charge ≤ d.plan.C)
    (hs : Reading.charge * d.plan.g ≤ d.plan.ζ/2) (hh : 0 ≤ H)
    (he : d.plan.d i = ((Real.exp (d.atTime (i+1))/Real.exp (d.atTime i))^2)⁻¹) :
    (d.rows d.heatBill).StationaryStep d.plan X H i := by
  let U := d.rows d.heatBill
  let b := d.plan
  have hD : 0 ≤ U.D i X := ENNReal.toReal_nonneg
  have hF : 0 ≤ U.F i X := d.heat_fourth_nonneg i X
  have hf : U.F (i+1) X ≤ b.d i*U.F i X + b.a*b.g*H := by
    have hu := (d.heat_valid i hi.le X).transport (g:=d.signal (i+1) X)
      (sq_pos_of_pos (Real.exp_pos (d.atTime i)))
      (sq_pos_of_pos (Real.exp_pos (d.atTime (i+1))))
      ((Fourth.Thermal.cut_bounds i (sq_nonneg _)).2.trans
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
          (d.ordered (mem_Iic.mpr hi.le) (mem_Iic.mpr hi) (Nat.le_succ i))) 2)) hd.projected
    rw [← div_pow,← inv_div,inv_pow] at hu
    change d.heatFourth (i+1) X ≤ d.plan.d i*d.heatFourth i X + _
    rw [heatFourth,heatFourth,Fourth.Thermal.cut_succ,he]
    exact hu
  refine ⟨?_,hf.trans (add_le_add (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (b.scale i hi).1 hc₁) hF) le_rfl),?_⟩
  · change |(d.rows d.bill).m i X - d.plan.d i*(d.rows d.bill).m (i+1) X| ≤ _
    rw [d.signal_mass,d.signal_mass,he]
    have hu := hd.scalar
    rw [increment,Pi.sub_apply,abs_sub_comm,← abs_of_nonneg (sq_nonneg (Real.exp (d.atTime i))),
      ← abs_mul,mul_sub] at hu
    rw [show ((Real.exp (d.atTime (i+1))/Real.exp (d.atTime i))^2)⁻¹ *
        (Real.exp (d.atTime (i+1))^2 * d.signal (i+1) X 0) =
      Real.exp (d.atTime i)^2 * d.signal (i+1) X 0 by field_simp;ring]
    exact hu
  have hz : 0 ≤ d.fluctuation i X H := by
    change 0 ≤ b.R*(b.b*U.D i X + |U.b i X|/b.g) + b.a*b.ζ*H/2
    exact add_nonneg (mul_nonneg b.loss (add_nonneg (mul_nonneg b.step hD)
      (div_nonneg (abs_nonneg _) b.coupling.le)))
      (div_nonneg (mul_nonneg (mul_nonneg b.factor b.seed) hh) (by norm_num))
  have hd := d.heat_charge_residue (i+1) hi X hz hd.centered
  have hf' : d.heatCharge X (i+1) ≤
      |U.m (i+1) X|+‖U.z (i+1) X‖+b.d i*U.F i X + b.a*b.g*H :=
    (add_le_add le_rfl hf).trans_eq (add_assoc _ _ _).symm
  have hu : Reading.charge * d.heatCharge X (i+1) ≤
      b.C*(|U.m (i+1) X|+‖U.z (i+1) X‖+b.d i*U.F i X) + b.a*b.ζ*H/2 := by
    refine (mul_le_mul_of_nonneg_left hf' Reading.charge_nn).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hc
      (add_nonneg (by positivity) (mul_nonneg (b.scale i hi).1 hF))) ?_
    exact (le_of_eq (by ring : Reading.charge * (b.a*b.g*H) = Reading.charge*b.g*(b.a*H))).trans
      ((mul_le_mul_of_nonneg_right hs (mul_nonneg b.factor hh)).trans_eq (by ring))
  refine hd.trans ((add_le_add le_rfl hu).trans_eq ?_)
  change b.R*(b.b*U.D i X + |U.b i X|/b.g) + b.a*b.ζ*H/2 + _ = _
  ring

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
