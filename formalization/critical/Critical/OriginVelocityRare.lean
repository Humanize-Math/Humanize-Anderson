import Critical.OriginVelocityPacking
import Critical.OriginVelocityPair

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovRareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovRareTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}

variable {y}



open Set

theorem RMS.exception (hm : Measurable X) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {S : Set Ω} (hs : MeasurableSet S) (hc : 0 ≤ D) (hp : (μ).real S ≤ D^2)
    (hu : ∀ᵐ z ∂μ, ‖X z‖ ≤ B)
    (hl : ∀ᵐ z ∂μ, z ∉ S → ‖X z‖ ≤ A) :
    RMS P X (A+B*D) := by
  let f := S.indicator (fun _ => B)
  have he : Modulation.Energy P f (B*D) := by
    have heq : (fun z => f z^2) = S.indicator (fun _ => B^2) := by
      ext z
      by_cases h : z ∈ S <;> simp [f,h]
    refine ⟨by positivity, fun z => indicator_nonneg (fun _ _ => hb) z,
      measurable_const.indicator hs,?_,?_⟩
    · rw [heq]
      exact (integrable_const _).indicator hs
    · rw [heq,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)
  have hh : Modulation.Energy P (fun _ => A) A :=
    ⟨ha,fun _ => ha,measurable_const,integrable_const _,by simp⟩
  have hh₀ := hh.add he
  have h₀ : ∀ᵐ z ∂μ, ‖X z‖^2 ≤ (A+f z)^2 := by
    filter_upwards [hu,hl] with z h₁ h₂
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_cases hz : z ∈ S
    · rw [show f z = B from indicator_of_mem hz _]
      exact h₁.trans (le_add_of_nonneg_left ha)
    · rw [show f z = 0 from indicator_of_not_mem hz _,add_zero]
      exact h₂ hz
  have hi : Integrable (fun z => ‖X z‖^2) μ := hh₀.int.mono'
    (hm.norm.pow_const _).aestronglyMeasurable (by
      filter_upwards [h₀] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hz)
  exact ⟨hm,hh₀.pos,fun _=>norm_nonneg _,hm.norm,hi,
    (integral_mono_ae hi hh₀.int h₀).trans hh₀.bound⟩

def priceRare (J B C δ κ L D : ℝ) :=
  accuracy J B C δ * Real.exp (-(κ*L)) + 2*magnitude J B δ*D

theorem accuracy_nn (h : Frame y w B C κ) (hj : 0 ≤ J) :
    0 ≤ accuracy J B C δ := by
  have := y.pos
  have := h.cost
  have := h.price
  unfold accuracy statePrice distancePrice
  positivity

theorem magnitude_nn (hj : 0 ≤ J) : 0 ≤ magnitude J B δ := by unfold magnitude; positivity

theorem priceRare_nn (h : Frame y w B C κ) (hj : 0 ≤ J) (hd : 0 ≤ D) :
    0 ≤ priceRare J B C δ κ L D :=
  add_nonneg (mul_nonneg (accuracy_nn h hj) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (by norm_num) (magnitude_nn hj)) hd)

theorem Frame.local_rare {Λ : Type} [MeasurableSpace Λ] {b₀ : Contact Λ δ} (h : Frame b₀ w B C κ)
    (hm : Measurable X) (hj : 0 ≤ J)
    {S : Set Ω} (hs : MeasurableSet S) (hd : 0 ≤ D) (hp : (μ).real S ≤ D^2)
    (hu : ∀ᵐ z ∂μ, ‖X z‖ ≤ 2*(w^2*magnitude J B δ))
    (ha : ∀ᵐ z ∂μ, z ∉ S → ‖X z‖ ≤ w^2*(accuracy J B C δ*Real.exp (-(κ*((L*w)/w))))) :
    RMS P X (w^2*priceRare J B C δ κ L D) := by
  have hw := h.lower
  refine (RMS.exception hm (by have := accuracy_nn h hj;positivity)
    (by have : 0 ≤ magnitude J B δ := magnitude_nn hj; positivity)
    hs hd hp hu ha).weaken ?_
  rw [mul_div_cancel_right₀ _ hw.ne',priceRare]
  exact le_of_eq (by ring)

end Residual
end Critical.Trajectory.FirstContact.Outer

