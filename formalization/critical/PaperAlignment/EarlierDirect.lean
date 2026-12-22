import PaperAlignment.EarlierCollect
import PaperAlignment.EarlierModulus

/-! No interior term remains in the comparison for the unmodified bare derivative. -/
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


def bareEntry (V : Input) (a : PT) (z : ℕ → Ω) :=
  Reading.report (obsA).positive
    (sandwich (obsA) z V.2.1 ((h₀).initialJet V s.surface z)) a

variable {γ η : ℝ}

theorem bare_delta
    (h : d.NearInputs e V x R (J*Real.exp (-(γ*(R/obsR)))) z z')
    (hx : dist x a.1 ≤ R/240) (hy : dist x a.2 ≤ R/240)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hS : (obsA).S ≤ A^i*s.startTime) (hJ : 0 ≤ J)
    (hη : η ≤ earlierDecay q/10) (hγ : η ≤ γ) :
    let Y := A^i*s.startTime*((h₀).width z+(h₀).width z')
    ‖d.bareEntry e V a z'-d.bareEntry e V a z‖ ≤
      initialCost β (earlierC q) (q.setup.potential*A^i) J Y *
        shortSize s V * Real.exp (-(η*(R/obsR))) := by
  intro Y
  obtain ⟨hs,hR,hF,hg',_,ht⟩ := h
  obtain ⟨hC,hδ,hu,hf⟩ := d.earlier_columns e hs z
  have ha := s.pos
  have hb := q.beta
  have hc := q.setup.bound
  have h₀' := s.startTime_pos
  have h₁ := (obsA).positive
  have hw := (h₀).width_nn z
  have hw' := (h₀).width_nn z'
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hV := shortSize_nn s V
  have hU : ‖kinetic V.2.1‖ ≤ shortSize s V := le_add_of_nonneg_left (by positivity)
  have he (v : ℕ → Ω) : (obsA).S*‖(obsA).b.V v‖ ≤ q.setup.potential*A^i :=
    (mul_le_mul hS ((h₀).bounded e.bound (restore W v)) (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp; ring)
  let T (u) := (h₀).initialJet V s.surface u
  have hi (v : ℕ → Ω) : ‖T v‖ ≤ shortSize s V*(h₀).width v :=
    (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)).trans
      ((h₀).initial_short hg V v)
  have hj : (obsA).S*‖T z'‖ ≤ Y*shortSize s V := by
    refine (mul_le_mul hS ((hi _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hw) hV)) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold Y
    ring
  have hl : (obsA).S*‖T z'-T z‖ ≤ Y*shortSize s V :=
    (mul_le_mul hS ((norm_sub_le _ _).trans (add_le_add (hi z') (hi z)))
      (norm_nonneg _) (by positivity)).trans_eq (by unfold Y;ring)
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
        (by norm_num : (0:ℝ) ≤ 8)) hU (norm_nonneg _) (by positivity)) hj) hb.le).trans_eq ?_
    ring
  have hh := earlier_sandwich V.2.1 (Real.exp_pos y) hR hx hy hu hδ.le
    (div_nonneg hF h₁.le) le_rfl hg' ht hf
  have h₂ := earlier_gain_bound (Real.exp_pos y) hR h₁ hη hγ hJ hk
    (by rw [mul_div_cancel₀ _ h₁.ne'] : (obsA).S *
      (J*Real.exp (-(γ*(R/obsR)))/(obsA).S) ≤ _)
  have h₃ := earlier_gain_bound (Real.exp_pos y) hR h₁ hη hγ le_rfl hl
    (by rw [mul_zero,zero_mul] : (obsA).S*0 ≤ _)
  rw [mul_zero,add_zero,mul_assoc Y] at h₃
  exact hh.trans (earlier_bill_bound hb hC.le (by positivity) hJ hY
    ((norm_nonneg _).trans (earlier_marked_norm (obsA) z' V.2.1 (T z')))
    h₂ h₃ hq (Real.exp_pos _).le (by ring))

end Board
end Gauge
end Critical.Shield.Method.Vary