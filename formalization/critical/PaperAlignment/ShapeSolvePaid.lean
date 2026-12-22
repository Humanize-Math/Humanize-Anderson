import PaperAlignment.ShapeSolveChange

/-! The three transported terms have an actual order-128 bound on the upper event. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open Radii TwoLoop.Return.Difference
open Lifts (MatrixData)
open scoped ENNReal FixedMass
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {N A C θ g H a b : ℝ} {j : ℕ}
local notation "Bloc" => Velocity MatrixData
local notation "PT" => UnitTorus × UnitTorus
local notation "rad" => Tangent.Radii.radius N A θ
local notation "last" => Tangent.Radii.count N A θ

namespace Sensor
variable (d : Sensor μ N A θ) {v : Bloc}

open Trajectory.FirstContact RealAxis
open Shield.Method.Vary.Gauge.Shot (sandwich)
open Shield.Method.Vary.Gauge.Board (PointRoom)
local notation "Op" => UnitTorusOperator

def transport (v : Bloc) (j : ℕ) (g : ℝ) :=
  (N^θ)^(1/8:ℝ)*((N^θ)⁻¹*d.rows.D j v + |d.rows.b j v|/g)

def reserve (N H : ℝ) := N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8

variable {d}
namespace Pair
variable (p : d.Pair v j)

structure Paid (g H : ℝ) : Prop where
  free : ∀ x, MemLp (p.moved x) 128 (d.law (j+1)) ∧
    eLpNorm (p.moved x) 128 (d.law (j+1)) ≤ ENNReal.ofReal (d.transport v j g + reserve N H)
  green : ∀ x, MemLp (p.drift x) 128 (d.law (j+1)) ∧
    eLpNorm (p.drift x) 128 (d.law (j+1)) ≤ ENNReal.ofReal (reserve N H)
  insertion : ∀ x, MemLp (p.jump x) 128 (d.law (j+1)) ∧
    eLpNorm (p.jump x) 128 (d.law (j+1)) ≤ ENNReal.ofReal (reserve N H)

variable [IsProbabilityMeasure μ] {p}

theorem Paid.bound (h : p.Paid g H) (hj : j < last) (hr : Regime C N θ)
    (hg : 0 < g) (hq : g^2*N ≤ 64) (hh : 0 ≤ H)
    (hu : PointRoom N) (hm : d.Mean v j g H) :
    d.depth (j+1) v ≤ ENNReal.ofReal (d.transport v j g + N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/2
      + Reading.charge*d.meanBill (j+1) v) := by
  refine iSup_le fun x => ?_
  let μ' := d.law (j+1)
  let f := p.moved x
  let e := p.drift x
  let y := p.jump x
  let c := fun _ : Ω => p.change x
  let u := fun _ : Ω => d.center (j+1) hj v x
  have he : d.sample (j+1) v x = f + e - y - c + u := by
    funext z
    exact sub_eq_iff_eq_add.mp (p.restart hj x z)
  have hc : eLpNorm c 128 μ' ≤ ENNReal.ofReal (reserve N H) := by
    refine (eLpNorm_mono_measure c (d.le _)).trans ?_
    have hb : ∀ᵐ z ∂μ, ‖c z‖ ≤ reserve N H := .of_forall fun _ =>
      p.change_price hj hr hg hq hh hu hm x
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  have hu' : eLpNorm u 128 μ' ≤ ENNReal.ofReal (Reading.charge*d.meanBill (j+1) v) := by
    refine (eLpNorm_mono_measure u (d.le _)).trans ?_
    have hb : ∀ᵐ z ∂μ, ‖u z‖ ≤ Reading.charge*d.meanBill (j+1) v :=
      .of_forall fun _ => d.diagonal (j+1) hj v x
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  have hp : (1:ℝ≥0∞) ≤ 128 := by norm_num
  have hn := zero_lt_one.trans_le hr.ready.large
  have ht : 0 ≤ reserve N H := by unfold reserve; positivity
  have hs : 0 ≤ d.transport v j g := by
    have hd := (d.nonnegative v j hj.le).1
    unfold transport
    positivity
  have hk := mul_nonneg Reading.charge_nn (d.bill_nn (j+1) hj v)
  have hf := (h.free x).1.1
  have h₁ := (h.green x).1.1
  have h₂ := (h.insertion x).1.1
  have h₃ : AEStronglyMeasurable c μ' := aestronglyMeasurable_const
  have h₄ : AEStronglyMeasurable u μ' := aestronglyMeasurable_const
  rw [he]
  refine (eLpNorm_add_le (((hf.add h₁).sub h₂).sub h₃) h₄ hp).trans ?_
  refine (add_le_add (eLpNorm_sub_le ((hf.add h₁).sub h₂) h₃ hp) hu').trans ?_
  refine (add_le_add (add_le_add (eLpNorm_sub_le (hf.add h₁) h₂ hp) hc) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (eLpNorm_add_le hf h₁ hp)
    (h.insertion x).2) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add (h.free x).2 (h.green x).2)
    le_rfl) le_rfl) le_rfl).trans_eq ?_
  rw [←ENNReal.ofReal_add (add_nonneg hs ht) ht,
    ←ENNReal.ofReal_add (add_nonneg (add_nonneg hs ht) ht) ht,
    ←ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hs ht) ht) ht) ht,
    ←ENNReal.ofReal_add (by positivity) hk]
  congr 1
  unfold reserve
  ring

end Pair

end Sensor
end Critical.Tangent.Match.ShapeSolve
