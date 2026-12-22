import Critical.AnnulusBallBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "touching" => fun x => Room.touch (h₀) l x \ E

theorem price_uniform (hk : k ≤ endIndex) (hl : l < level s N θ k)
    (ha : (h₀).Activation (level s N θ k) (Real.exp (-(1/50)*A)))
    {F : (ℕ → Ω) → ℝ} (hb : Bound ν₀ 256 F D)
    (hf : ∀ᵐ z ∂d.pointLaw k, ∀ x, d.sensor (X:=X) hk l z x ≤ F z)
    (he : 7^4*(D*Real.exp (-(A/12800))) ≤ (A^32)⁻¹*H) :
    d.SensorPrice X k l H c := by
  let G := fun z => ‖hb.measured.mk F z‖
  have hm : Measurable G := hb.measured.stronglyMeasurable_mk.measurable.norm
  have hn := hb.measured.ae_eq_mk
  have hg : Bound ν₀ 256 G D := hb.major hm.aestronglyMeasurable
    (hn.mono fun z hz => by unfold G; rw [hz,norm_norm])
  have ht : Guard (d.pointLaw k) ((h₀).touch l) (fun z _ => G z) ((A^32)⁻¹*H) := by
    refine Guard.paid ((h₀).touch_measurable l) (hm.comp measurable_fst)
      (fun z _ => norm_nonneg _) (fun z => ⟨G z,fun _ => le_rfl⟩) ?_
    intro x
    have hu := mul_nonneg hb.pos (Real.exp_pos (-(A/12800))).le
    refine Bound.mono_measure (Bound.mono
      ((h₀).touch_sum l (by decide : (128:ℕ) ≠ 0)
        (hl.trans_le (s.scheduled d.fit d.small hk).bound) x hm hu ?_) he)
      Measure.restrict_le_self
    intro i
    apply Bound.indicator _ ((h₀).occupied_meas l i)
    apply hg.short
    rw [alarmCell,m.readMask_real,show -256*(A/12800) = -(1/50)*A by ring]
    exact ha l hl i
  obtain ⟨Y,hY,hy,h₁,h₂,h₃⟩ := ht
  refine ⟨∅,MeasurableSet.empty,measureReal_empty.trans_le (Real.exp_pos _).le,
    Y,hY,hy,h₁,h₂,?_⟩
  filter_upwards [hf,h₃,ae_mono (show d.pointLaw k ≤ ν₀ from Measure.restrict_le_self) hn]
    with z hz ht he
  intro _ _ x y hx hy
  exact (hz y).trans ((he.le.trans (le_abs_self _)).trans (ht y ((h₀).touched l z x y hx hy)))


theorem price_uniform_eventually (r : ℕ) :
    ∀ᶠ A in atTop, ∀ {H : ℝ}, 0 ≤ H →
      7^4*(A^r*(Real.exp (A/25600)*H)*Real.exp (-(A/12800))) ≤ (A^32)⁻¹*H := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(32+r)) (1/25600)
    (by norm_num)).eventually (gt_mem_nhds (show (0:ℝ) < 1 / 7^4 by norm_num))
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with A ha hA H hH
  have he : A^(32+r)*Real.exp (-(A/25600)) ≤ 1 / 7^4 := by
    simpa only [Real.rpow_natCast,div_eq_mul_inv,neg_mul,one_mul,mul_comm A] using ha.le
  rw [pow_add,mul_assoc] at he
  have hx : 7^4*(A^r*Real.exp (-(A/25600))) ≤ (A^32)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity)]
    linarith only [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx hH)
  rw [show -(A/25600) = A/25600 + -(A/12800) by ring,Real.exp_add]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

