import PaperAlignment.EarlierCollect
import PaperAlignment.EarlierFirstActive

/-! Uniform bare and intermediate two-sample estimates for the actual initial and inserted jet. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



variable {x : UnitTorus} {z z' : ℕ → Ω}
local notation "UV" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)
open Shot

local notation "obsR" => Real.exp y
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e


variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {V : Input} {F : ℝ} {a : PT}

theorem first_at (h : d.NearInputs e V x R F z z') (hx : dist x a.1 ≤ R/240)
    (hy : dist x a.2 ≤ R/240) :
    let T := d.firstVariation y V z
    let U := d.firstVariation y V z'
    ‖Reading.report (obsA).positive (sandwich (obsA) z' V.2.1 U) a -
      Reading.report (obsA).positive (sandwich (obsA) z V.2.1 T) a‖ ≤
      earlierBill (earlierC q) β (obsA).S (earlierLegFee (obsA) z' V.2.1 U)
        (earlierGain obsR R (earlierDecay q) ((obsA).b.V z'-(obsA).b.V z) (F/(obsA).S))
        (earlierGain obsR R (earlierDecay q) (U-T) (d.firstCharge x R y z z' V)) := by
  intro T U
  obtain ⟨hs,hR,hF,hg,_,ht⟩ := h
  obtain ⟨_,hδ,hu,hf⟩ := d.earlier_columns e hs z
  have hh : EarlierOn x R (U-T) (d.firstCharge x R y z z' V) := by
    unfold U T
    rw [firstVariation,firstVariation,add_sub_add_comm]
    have hh := ht.plus (innerCharge_test (s:=s)
      (Q:=d.firstInsert V z) (U:=d.firstInsert V z') (D:=Finset.Ico 0 (s.grid.firstFace y)))
    rw [zero_add] at hh
    exact hh
  exact earlier_sandwich _ (Real.exp_pos _) hR hx hy hu hδ.le
    (div_nonneg hF (obsA).positive.le) (by unfold firstCharge; exact innerCharge_nonneg)
    hg hh hf

theorem changes_at (h : d.NearInputs e V x R F z z') (hx : dist x a.1 ≤ R/240)
    (hy : dist x a.2 ≤ R/240) (hi : i ≤ endIndex) (X : TangentV) :
    let c := -(scaling w A (r₀) X)
    let T := c • d.changeSum y hi X z
    let U := c • d.changeSum y hi X z'
    ‖Reading.jump (obsA) z' U a - Reading.jump (obsA) z T a‖ ≤
      (obsA).S*(2*earlierC q*F*‖U‖+(earlierC q)^2*
        earlierGain obsR R (earlierDecay q) (U-T) (‖c‖*d.changeCharge hi X x R y z z')) := by
  intro c T U
  obtain ⟨hs,hR,_,_,hp,_⟩ := h
  obtain ⟨_,hδ,_,hf⟩ := d.earlier_columns e hs z
  obtain ⟨_,_,_,hg⟩ := d.earlier_columns e hs z'
  refine earlier_jump_pair (a:=d.point e) (U:=U) (T:=T) (z:=z) (z':=z') (K:=‖c‖*d.changeCharge hi X x R y z z')
    (Real.exp_pos y) hR hx hy hδ.le
    (mul_nonneg (norm_nonneg c) (by unfold changeCharge; exact innerCharge_nonneg)) ?_ hf hg hp
  unfold U T
  rw [←smul_sub]
  unfold changeSum changeCharge
  exact EarlierOn.scale innerCharge_test c

theorem all_insertions_at (h : d.NearInputs e V x R F z z') (hx : dist x a.1 ≤ R/240)
    (hy : dist x a.2 ≤ R/240) (T : Op) :
    ‖Reading.jump (obsA) z' T a - Reading.jump (obsA) z T a‖ ≤
      2*earlierC q * F*((obsA).S*‖T‖) := by
  obtain ⟨hs,hR,_,_,hp,_⟩ := h
  obtain ⟨_,hδ,_,hf⟩ := d.earlier_columns e hs z
  obtain ⟨_,_,_,hg⟩ := d.earlier_columns e hs z'
  have hh := earlier_jump_pair (a:=d.point e) (U:=T) (T:=T) (z:=z) (z':=z')
    (Real.exp_pos y) hR hx hy hδ.le le_rfl
    (EarlierOn.zero_of_equal fun _ _ => rfl) hf hg hp
  rw [earlierGain,sub_self,norm_zero,zero_mul,mul_zero,add_zero,mul_zero,add_zero] at hh
  exact hh.trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary