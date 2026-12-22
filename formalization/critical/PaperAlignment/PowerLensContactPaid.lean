import PaperAlignment.PowerLensContactMajor
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactPaid : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal
variable {r κ D : ℝ} {a v o : ℕ}


variable [HeatRatio]
variable {Z : ℝ} {f : ℕ}


variable {G : ℝ} {D₀ D₁ : Set (ℕ → Ω)} {n : ℕ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ}
  {b : EarlierDrift} {E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "n₀" => (⌊A⌋₊:ℝ)


theorem contact_price_paid (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (b : EarlierDrift)
    (n : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℕ, ∀ᶠ A in atTop, ∀ H D : ℝ, 0 ≤ H → D ≤ Real.exp A*H →
      contactCharge hσ uσ g b n G ((A^v)⁻¹*H) (Real.exp (-3*A)*D) ≤ C*((A^v)⁻¹*H) := by
  let c := briefGain q hσ uσ
  let K := (↑(2*(2*n)+1:ℕ)) * (contactFirst hσ g+c*G*contactSecond b)
  let L := (1+c*(G+1))+(1+c*G)
  have hc : 0 ≤ c := by unfold c briefGain; positivity
  have ha : 0 ≤ contactFirst hσ g := by unfold contactFirst; positivity
  have hb : 0 ≤ contactSecond b := by
    have := strip_warm_factor_nn b.hκ b.L (Real.exp_pos (2*b.κ)).le
    unfold contactSecond
    positivity
  have hk : 0 ≤ K := by unfold K; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨K+L,add_nonneg hk hl,?_⟩
  intro v
  filter_upwards [Cloud.eventual_half (by norm_num : (0:ℝ)<2) v,
    eventually_gt_atTop (0:ℝ)] with A he ha
  intro H D hH hD
  have hu : Real.exp (-3*A)*D ≤ (A^v)⁻¹*H := by
    refine le_trans (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le) ?_
    rw [←mul_assoc,←Real.exp_add,show -3*A+A = -2*A by ring]
    rw [Real.rpow_neg ha.le,Real.rpow_natCast] at he
    exact mul_le_mul_of_nonneg_right (he.trans (half_le_self (by positivity))) hH
  rw [add_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hl))
  unfold contactCharge K L c
  exact le_of_eq (by ring)

theorem contact_q_positive (hk : k ≤ endIndex) (X : TangentV) (hH : 0 ≤ H)
    (hn : 100 ≤ Real.log N) :
    0 ≤ d.mildFullMajor hσ X H k ∧ H ≤ Real.exp A*d.mildFullMajor hσ X H k := by
  have ha := d.fit.pos hk
  have hb := d.fit.pos (Nat.zero_le (endIndex))
  have hr : rad k ≤ 1 := (Real.log_nonpos_iff ha.le).mp
    ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have h₁ : H ≤ d.mildFullHeight hσ X H :=
    (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by positivity) _)
       ENNReal.toReal_nonneg)).trans (d.contact_current_height hσ hk X H)
  have h₂ : Real.exp (-A)*H ≤ d.mildFullMajor hσ X H k := by
    refine mul_le_mul ?_ h₁ hH (by positivity)
    have he : Real.exp (-A) ≤ (r₀)/rad k :=
      (d.origin_radius_lower hn).trans (le_div_self hb.le ha hr)
    refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le he (by norm_num : (0:ℝ) ≤ 1/4))
    rw [←Real.exp_mul,Real.exp_le_exp]
    linarith only [s.pos]
  refine ⟨(mul_nonneg (Real.exp_pos _).le hH).trans h₂,?_⟩
  rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h₂

end Board
end Gauge
end Critical.Shield.Method.Vary
end
