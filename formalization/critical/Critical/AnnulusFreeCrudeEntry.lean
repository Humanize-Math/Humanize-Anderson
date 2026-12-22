import Critical.AnnulusFreeCrudeSandwich
import Critical.TransitArcMeanRow
import Critical.TransitPointBlock
import Critical.AnnulusEvenOutput
import Critical.MeterAccount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local notation "Atom" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator
open Even Board Tangent.Match
variable {x e : State} {r H θ : ℝ} {E F : Set (ℕ → Ω)}

theorem reading_speed (hr : 0 < r) (hg : 0 < x.2.1) (e : State) :
    ‖forward r x.2.1 (readingVelocity r x.2.1 e)‖ = ‖e‖ := by
  rw [reading_forward hr hg]
  simp [Prod.norm_def, norm_nonneg e]

namespace Shot
variable {t : ℝ} (p : s.Shot t) (h : s.Room (-A,x,0))
local notation "a₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace t

theorem reading_block (hr : 0 < r) (hg : 0 < x.2.1) (e : State)
    (U : (ℕ → Ω) → Op) (z : ℕ → Ω) :
    p.blockRow h r (readingVelocity r x.2.1 e) U z =
      sandwich (a₀) z e (h.tangentJet (k₀) z (0,e,0) - U z) := by
  let v := forward r x.2.1 (readingVelocity r x.2.1 e)
  change sandwich (a₀) z v.2.1 (h.tangentJet (k₀) z v) + p.noiseRow h U z = _
  have hv : v = (0,e,0) := reading_forward hr hg e
  rw [hv]
  simp only [sandwich,noiseRow,sub_mul,←add_sub_assoc,mul_sub,smul_sub,
    Complex.ofReal_neg,neg_smul,sub_neg_eq_add]

theorem reading_moment (hr : 0 < r) (hg : 0 < x.2.1) (e : State)
    (U : (ℕ → Ω) → Op) (ha : s.Account (Real.exp (2*A)))
    (hv : Capped ν₀ 256 (fun z => h.tangentJet (k₀) z
      (forward r x.2.1 (readingVelocity r x.2.1 e)))
      (Real.exp ((historyExponent m+52)*A)*‖e‖))
    (hu : Capped ν₀ 256 U (Real.exp ((historyExponent m+52)*A)*‖e‖)) (u : Atom) :
    let Y := Real.exp ((historyExponent m+52)*A)*‖e‖
    Capped ν₀ 256 (p.blockEntry h r (readingVelocity r x.2.1 e) U u)
      (sandwichPrice β * (Y + (Y+Y))) := by
  intro Y
  have hc := sandwichPrice_nonneg q.beta
  have hs : s.reserve ≤ Real.exp (8*A) := by
    refine ha.reserve.trans_eq ?_
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  have hs' : s.reserve * ‖e‖ ≤ Y := by
    refine mul_le_mul_of_nonneg_right (hs.trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _)
    linarith only [s.pos,mul_nonneg (historyExponent_nonneg m) s.pos.le]
  have h₀ : 0 ≤ Y := by unfold Y; positivity
  rw [reading_forward hr hg] at hv
  refine (hv.sub hu (by decide)).affine (by decide) h₀ hc ?_
  filter_upwards with z
  change ‖Reading.report (a₀).positive (p.blockRow h r (readingVelocity r x.2.1 e) U z) u‖ ≤ _
  rw [p.reading_block h hr hg]
  refine (h.sandwich_contact p.bound p.arc z e _ u).trans ?_
  exact mul_le_mul (mul_le_of_le_one_right hc (h.observation_time p.bound p.arc))
    (add_le_add hs' le_rfl) (add_nonneg (mul_nonneg s.reserve_pos.le (norm_nonneg _))
      (norm_nonneg _)) hc

end Shot

end Gauge
end Critical.Shield.Method.Vary
