import PaperAlignment.PowerLensSandwich
import PaperAlignment.EarlierProbePrepared
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensOuterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1650000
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
variable {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100)

def lensRawC (q : Plan β) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100) :=
  (Room.lens_compact_pulse q hσ₁ uσ₁).choose

def lensCost (q : Plan β) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100) :=
  lensIncrease β (lensRawC q hσ₁ uσ₁)

def lensDecay (q : Plan β) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100) :=
  (Room.lens_compact_pulse q hσ₁ uσ₁).choose_spec.choose

theorem lensCost_pos (q : Plan β) : 0 < lensCost q hσ₁ uσ₁ := by
  have hc : 0 < lensRawC q hσ₁ uσ₁ := (Room.lens_compact_pulse q hσ₁ uσ₁).choose_spec.choose_spec.1
  have hb := q.beta
  unfold lensCost lensIncrease
  positivity

theorem lens_columns (hs : Alarm.Thermal.Slender y) (z : ℕ → Ω) :
    0 < lensRawC q hσ₁ uσ₁ ∧ 0 < lensDecay q hσ₁ uσ₁ ∧
    ∀ x, ‖shortNormal (obsA) hσ₁ x‖ ≤ lensRawC q hσ₁ uσ₁/(obsA).S^2 ∧
      CompactInput ((obsA).G z (shortNormal (obsA) hσ₁ x)) x obsR
        (lensRawC q hσ₁ uσ₁/(obsA).S) (lensDecay q hσ₁ uσ₁) := by
  obtain ⟨hc,hd,h⟩ := (Room.lens_compact_pulse q hσ₁ uσ₁).choose_spec.choose_spec
  exact ⟨hc,hd,h (h₀) e.bound e.arc hs (obsA).positive le_rfl z⟩

theorem lens_first_at (h : d.NearInputs e V x R F z z') (hx : dist x a.1 ≤ R/240)
    (hy : dist x a.2 ≤ R/240) :
    let T := d.firstVariation y V z
    let U := d.firstVariation y V z'
    ‖Reading.shortReport (obsA).positive hσ₁ (sandwich (obsA) z' V.2.1 U) a -
      Reading.shortReport (obsA).positive hσ₁ (sandwich (obsA) z V.2.1 T) a‖ ≤
      earlierBill (lensCost q hσ₁ uσ₁) β (obsA).S (earlierLegFee (obsA) z' V.2.1 U)
        (earlierGain obsR R (lensDecay q hσ₁ uσ₁) ((obsA).b.V z'-(obsA).b.V z) (F/(obsA).S))
        (earlierGain obsR R (lensDecay q hσ₁ uσ₁) (U-T) (d.firstCharge x R y z z' V)) := by
  intro T U
  obtain ⟨hs,hR,hF,hg,_,ht⟩ := h
  obtain ⟨hC,hδ,hf⟩ := d.lens_columns e hσ₁ uσ₁ hs z
  have hh : EarlierOn x R (U-T) (d.firstCharge x R y z z' V) := by
    unfold U T
    rw [firstVariation,firstVariation,add_sub_add_comm]
    have hh := ht.plus (innerCharge_test (s:=s)
      (Q:=d.firstInsert V z) (U:=d.firstInsert V z') (D:=Finset.Ico 0 (s.grid.firstFace y)))
    rw [zero_add] at hh
    exact hh
  exact lens_sandwich _ (Real.exp_pos _) hR hx hy hC hδ.le
    (div_nonneg hF (obsA).positive.le) (by unfold firstCharge; exact innerCharge_nonneg)
    hg hh hf

def lensFirstEntry (V : Input) (a : PT) (z : ℕ → Ω) :=
  Reading.shortReport (obsA).positive hσ₁
    (sandwich (obsA) z V.2.1 (d.firstVariation y V z)) a

variable {γ η : ℝ}

theorem lens_first_delta
    (h : d.NearInputs e V x R (J*Real.exp (-(γ*(R/obsR)))) z z')
    (hx : dist x a.1 ≤ R/240) (hy : dist x a.2 ≤ R/240)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hS : (obsA).S ≤ A^i*s.startTime) (hJ : 0 ≤ J)
    (hη : η ≤ lensDecay q hσ₁ uσ₁/10) (hγ : η ≤ γ)
    (hp : RateProbes s K) (hj : (1+allGain m K)^(s.grid.firstFace y) ≤ A^l)
    (hD : 0 ≤ F)
    (h₀' : d.firstCharge x R y z z' V ≤
      F*(A^l*((h₀).width z+(h₀).width z'))*shortSize s V*earlierDecayFloor η A (R/obsR)) :
    let Y := ((1+2*F)*A^(i+l)*s.startTime)*((h₀).width z+(h₀).width z')
    ‖d.lensFirstEntry e hσ₁ V a z'-d.lensFirstEntry e hσ₁ V a z‖ ≤
      initialCost β (lensCost q hσ₁ uσ₁) (q.setup.potential*A^i) J Y *
        shortSize s V * earlierDecayFloor η A (R/obsR) := by
  intro Y
  let Y₀ := A^(i+l)*s.startTime*((h₀).width z+(h₀).width z')
  have hh := d.lens_first_at e hσ₁ uσ₁ h hx hy
  obtain ⟨hs,hR,hF,hg',_,ht⟩ := h
  have hC := lensCost_pos hσ₁ uσ₁ q
  have ha := s.pos
  have hb := q.beta
  have hc := q.setup.bound
  have ht₁ := s.startTime_pos
  have h₁ := (obsA).positive
  have hw := (h₀).width_nn z
  have hw' := (h₀).width_nn z'
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hV := shortSize_nn s V
  have hU : ‖kinetic V.2.1‖ ≤ shortSize s V := le_add_of_nonneg_left (by positivity)
  have he (v : ℕ → Ω) : (obsA).S*‖(obsA).b.V v‖ ≤ q.setup.potential*A^i :=
    (mul_le_mul hS ((h₀).bounded e.bound (restore W v)) (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp; ring)

  have hY₀ : 0 ≤ Y₀ := by unfold Y₀; positivity
  have hY' : Y₀ ≤ Y := by
    refine (le_mul_of_one_le_left hY₀ (le_add_of_nonneg_right
      (by positivity : 0 ≤ 2*F))).trans_eq ?_
    unfold Y₀ Y
    ring
  let T (u) := d.firstVariation y V u
  have hi (v : ℕ → Ω) : ‖T v‖ ≤ A^l*shortSize s V*(h₀).width v := by
    have hu := early_vector (h₀) e.bound hg hp v V
    rw [d.first_jet (y:=y), Real.norm_of_nonneg ((h₀).width_nn v)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hV)
      ((h₀).width_nn v))
  have hj' : (obsA).S*‖T z'‖ ≤ Y*shortSize s V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hY' hV)
    refine (mul_le_mul hS ((hi _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hw) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold Y₀
    rw [pow_add]
    ring
  have hl : (obsA).S*‖T z'-T z‖ ≤ Y₀*shortSize s V :=
    (mul_le_mul hS ((norm_sub_le _ _).trans (add_le_add (hi z') (hi z)))
      (norm_nonneg _) (by positivity)).trans_eq (by unfold Y₀;rw [pow_add];ring)
  have hk : (obsA).S*‖(obsA).b.V z'-(obsA).b.V z‖ ≤ 2*(q.setup.potential*A^i) := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h₁.le).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add (he _) (he _)
  have hq : earlierLegFee (obsA) z' V.2.1 (T z') ≤
      ((8*(β+q.setup.potential*A^i+1)+Y)/β)*shortSize s V := by
    have hh := he z'
    rw [mul_comm] at hh
    unfold earlierLegFee
    refine (div_le_div_of_nonneg_right (add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hh) le_rfl)
        (by norm_num : (0:ℝ) ≤ 8)) hU (norm_nonneg _) (by positivity)) hj') hb.le).trans_eq ?_
    ring

  have h₂ := earlier_gain_floor (A:=A) (Real.exp_pos y) hR h₁ hη hJ hk
    (show (obsA).S * (J*Real.exp (-(γ*(R/obsR)))/(obsA).S) ≤ _ by
      rw [mul_div_cancel₀ _ h₁.ne']
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hγ
          (div_nonneg hR (Real.exp_pos _).le))))) hJ)
  have he : (obsA).S*d.firstCharge x R y z z' V ≤
      F*Y₀*shortSize s V*earlierDecayFloor η A (R/obsR) := by
    refine (mul_le_mul hS h₀' (by unfold firstCharge; exact innerCharge_nonneg)
      (by positivity)).trans_eq ?_
    unfold Y₀
    rw [pow_add]
    ring
  have h₃ := earlier_gain_floor (Real.exp_pos y) hR h₁ hη (by positivity) hl he
  rw [show (Y₀*shortSize s V+2*(F*Y₀*shortSize s V))*earlierDecayFloor η A (R/obsR) =
    Y*(shortSize s V*earlierDecayFloor η A (R/obsR)) by unfold Y₀ Y; ring] at h₃
  exact hh.trans (earlier_bill_bound hb hC.le (by positivity) hJ hY
    ((norm_nonneg _).trans (earlier_marked_norm (obsA) z' V.2.1 (T z')))
    h₂ h₃ hq (Real.exp_pos _).le rfl)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
