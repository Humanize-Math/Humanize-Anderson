import Critical.TangentThirdCross
import Critical.TangentThirdTree

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3PlatePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3PlatePriceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

namespace ThirdLocal
variable {q d s b : ℝ} {a r ξ η l k : Op} {u v : H}

open Shield.Method.Vary.Gauge.Shot (liftOp)
open Born
variable {δ γ c : ℝ} (y : Contact Ω δ)
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "bare₀" => fun z => ((y.S:ℂ) • y.bare z : Op)
local notation "ξ₀" => source φ W i y.S γ
local notation "η₀" => source ψ W i y.S γ
local notation "K₀" => y.a.shortGreen y.s
local notation "F₀" => freeNoise φ W i γ
local notation "T₀" => freeNoise ψ W i γ

open Touch Shield.Method Shield.Method.Paths Start
variable {j : ℕ} {S : Ω → Tape (j+1)} {π π' : Tape (j+1) → Tape j}
  {p : Seed.Cover w} {y φ ψ W i} {U V Q : Ω → Op}

open Tangent.Cubic (Price)
local notation "I" => PAM4D.Grid 4

theorem tree_budget (κ : ℝ) :
    ∀ᶠ t : ℝ in atTop, tree (readRadius t) κ ≤ t^(6:ℤ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),radius_fee κ] with t ht he
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (t^(-42:ℤ))^5)
  refine (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (tree_nonneg _ _) (by norm_num : (1:ℝ) ≤ 18)) (by positivity)).trans (he.trans_eq ?_)
  rw [← zpow_natCast (t^(-42:ℤ)), ← zpow_mul,← zpow_add₀ ht.ne']
  norm_num

theorem mix_budget (κ : ℝ) (hb : 0 ≤ B) :
    ∀ᶠ t : ℝ in atTop, mixCost B (readRadius t) κ*(t^(-42:ℤ))^4 ≤ t^(-161:ℤ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (3*(B*3+1)),
    tree_budget κ, tree_budget (κ/2)] with t ht hc h₁ h₂
  have hh : mixCost B (readRadius t) κ ≤ t*t^(6:ℤ) := by
    unfold mixCost
    refine le_trans (b:=3*(B*(3*t^(6:ℤ))+t^(6:ℤ))) (by gcongr) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
  rw [← zpow_natCast (t^(-42:ℤ)), ← zpow_mul,show t*t^(6:ℤ)=t^(7:ℤ) by
    rw [show (7:ℤ)=1+6 by decide,zpow_add₀ ht.ne',zpow_one],← zpow_add₀ ht.ne']
  norm_num

theorem ThirdSite.amplify {J : Op} {a : I → I → ℝ} (b : I → I → ℂ)
    (h : ThirdSite P S Λ y t w D L κ R c)
    (hf : Ordinary φ W i S Λ π y.S γ w t R)
    (hh : Clean φ W i y γ c w t R)
    (hg : 0 < γ) (hp : minimum (1/δ) ≤ t)
    (hj : Stencil y J w C) (hc : C ≤ t)
    (ha : angularFee (1/δ) C ≤ t)
    (he : t^(1000:ℤ)*Real.exp (-((κ/2)/264)*L) ≤ t^(-300:ℤ))
    (hα : ∀ i j, |a i j| ≤ B)
    (hm : mixCost B L κ*(t^(-42:ℤ))^4 ≤ t^(-161:ℤ)) :
    let U := amplified y.field (angle y J) a b
    (∀ i j, InFourth P (U i j)) ∧ Price y.S (t^(-161:ℤ)) (assembled P y.field U) := by
  intro U
  obtain ⟨p⟩ := Seed.cover h.setup.arrange.lower
  have hw := h.wiped hf hh hp p
  have hq := h.angular hf hh hj hc ha he p
  rw [show t^(-84:ℤ)=(t^(-42:ℤ))^2 by
    rw [← zpow_natCast (t^(-42:ℤ)),← zpow_mul];norm_num] at hq
  have ho : Odd P F₀ F₀ := fun i₀ j v e r l =>
    linear_three ((free_tones φ W i hg).plain i₀ j)
      ((free_tones φ W i hg).plain v e) ((free_tones φ W i hg).plain r l)
  rw [h.setup.time]
  exact ⟨mixed_finite hw hq,((h.setup.arrange.network p).price_amplified hw ho hq hα).weaken hm⟩

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
