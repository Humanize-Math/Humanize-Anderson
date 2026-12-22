import Critical.TransitFlatMeanStep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatResidueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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
local notation "T" => d.rows d.bill

def meanBill (X : Column) (i : ℕ) :=
  |(T).m i X|+‖(T).z i X‖+(T).F i X

def diagonal (i : ℕ) (X : Column) :=
  (d.shot i).centerValue h d.start X

theorem diagonal_price (i : ℕ) (hi : i ≤ d.plan.J) (X : Column) (x : UnitTorus × UnitTorus) :
    ‖d.diagonal i X x‖ ≤ Reading.charge * d.meanBill X i := by
  have hh : d.atTime i ≤ -β*A := (d.ordered (mem_Iic.mpr hi) (mem_Iic.mpr le_rfl) hi).trans_eq d.last
  have he : d.atTime i ≤ 0 := hh.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le)
  let p := d.shot i
  have hu : (h.contact p.bound p.arc).S ≤ 1 := under he
  have hr : (h.contact p.bound p.arc).S = Real.exp (d.atTime i)^2 := by
    change Real.exp (- -d.atTime i)^2 = _
    rw [neg_neg]
  have hx := p.center_bound h d.around d.start X hu x
  dsimp only at hx
  rw [hr] at hx
  rw [meanBill,d.signal_mass,d.signal_matrix,d.signal_fourth]
  exact hx

def pointLaw (i : ℕ) := (ν₀).restrict (h.safe (s.grid.firstFace (d.atTime i)))

def sampleEntry (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :=
  (d.shot i).blockEntry h d.start X ((d.motion i X).response (s.grid.firstFace (d.atTime i))) x

def residue (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :=
  d.sampleEntry i X x - fun _ => d.diagonal i X x

theorem residue_meas (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :
    AEStronglyMeasurable (d.residue i X x) (d.pointLaw i) := by
  let p := d.shot i
  let c := h.contact p.bound p.arc
  obtain ⟨M,hm,hM⟩ := d.bound i X
  have hu := (d.motion i X).moment d.large hM hm (by decide : (128:ℕ) ≠ 0) p.bound
  have hh := p.blockRow_mem h (a:=d.start) (X:=X) d.around (by decide : (128:ℕ) ≠ 0) hu
  let f (Z : UnitTorusOperator) := Reading.report c.positive Z x
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact (hf.comp_aestronglyMeasurable hh.1).sub aestronglyMeasurable_const

theorem charge_residue (i : ℕ) (hi : i ≤ d.plan.J) (X : Column) {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ x, eLpNorm (d.residue i X x) 128 (d.pointLaw i) ≤ ENNReal.ofReal D) :
    (T).D i X ≤ D + Reading.charge * d.meanBill X i := by
  have hh : 0 ≤ d.meanBill X i :=
    add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (d.F_nonnegative i X)
  have hm := mul_nonneg Reading.charge_nn hh
  change (d.depth i X).toReal ≤ _
  refine (ENNReal.toReal_le_of_le_ofReal (add_nonneg hd hm)) ?_
  rw [depth,Shot.blockNorm,ENNReal.ofReal_add hd hm]
  apply iSup_le
  intro x
  let f (z : ℕ → Ω) := d.diagonal i X x
  have hf : eLpNorm f 128 (d.pointLaw i) ≤ ENNReal.ofReal (Reading.charge*d.meanBill X i) := by
    refine (eLpNorm_mono_measure f Measure.restrict_le_self).trans ?_
    have hb : ∀ᵐ z ∂ν₀, ‖f z‖ ≤ Reading.charge * d.meanBill X i :=
      .of_forall fun _ => d.diagonal_price i hi X x
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  change eLpNorm (d.sampleEntry i X x) 128 (d.pointLaw i) ≤ _
  rw [show d.sampleEntry i X x = d.residue i X x + f from (sub_add_cancel _ _).symm]
  exact (eLpNorm_add_le (d.residue_meas i X x) (show AEStronglyMeasurable f (d.pointLaw i)
    from aestronglyMeasurable_const) (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add (ht x) hf)

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
