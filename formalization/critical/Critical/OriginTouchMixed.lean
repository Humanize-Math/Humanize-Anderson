import Critical.OriginTouchTrial

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchMixedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchMixedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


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



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l g s K : ℝ} {Λ : Ω → ℝ} 

def discrepancy (γ c : ℝ) (f : H) (z : Ω) : H :=
  (y.S:ℂ) • (y.bare z-freeNoise φ W i γ z+massDrift c) (wave ψ W i y γ f z)

theorem discrepancy_meas (γ c : ℝ) (f : H) :
    Measurable (discrepancy φ W i y ψ γ c f) := by
  have hm (u : H) : Measurable (fun z => (y.bare z-freeNoise φ W i γ z+massDrift c) u) :=
    ((y.b.meas u).neg.sub (free_meas φ W i γ u)).add (measurable_const (a := massDrift c u))
  have hc : Continuous (fun u : H => (y.S:ℂ) • u) := continuous_const.smul continuous_id
  exact hc.measurable.comp (measurable_operator_apply_random _ hm (wave_meas ψ W i y γ f))

theorem mixed_eq (γ c : ℝ) (f : H) (z : Ω) :
    mixed φ W i y ψ γ f z =
      (source ψ W i y.S γ z (wave φ W i y γ f z) + source φ W i y.S γ z (wave ψ W i y γ f z)) +
      (discrepancy φ W i y ψ γ c f z - drift y c (wave ψ W i y γ f z)) := by
  simp only [mixed,source,discrepancy,drift,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_add,smul_sub]
  abel

variable {φ W i y ψ} {F₀ : ℝ}

theorem mixed_history (h : Free ψ W i y γ A V)
    {n : ℕ} {S : ℕ → Ω → Op}
    (ht : Covered P T B) (hs : ∀ j < n, Covered P (S j) C)
    (he : ∀ z, (y.S:ℂ) • (y.bare z-freeNoise φ W i γ z+massDrift c) =
      T z - ∑ j ∈ Finset.range n, S j z)
    (hb : 2*((2+32*V)*B) ≤ A^4/2) (hc : 2*((n:ℝ)^2*((2+32*V)*C)) ≤ A^4/2)
    (f : H) : Fourth P (discrepancy φ W i y ψ γ c f) (A^4*‖f‖^2) := by
  let u := wave ψ W i y γ f
  let Y (j) (z) := S j z (u z)
  have hu := wave_meas ψ W i y γ f
  have hm (j) (hj : j < n) : Measurable (Y j) :=
    measurable_operator_apply_random _ (hs j hj).meas hu
  have act {X : Ω → Op} {a : ℝ} (hx : Covered P X a) :
      Fourth P (fun z => X z (u z)) ((2+32*V)*a*‖f‖^2) := by
    refine (h.second hx f).price ?_
    have hl := mul_le_of_le_one_right h.cost h.small
    obtain ⟨_,ha,-⟩ := hx
    have hh := ha.positive
    have hv := h.cost
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖f‖))
      (by positivity : 0 ≤ 16*a)).trans (by
        linarith only [mul_nonneg hh (sq_nonneg ‖f‖),mul_nonneg (mul_nonneg hh hv) (sq_nonneg ‖f‖)])
  have hh := Residual.fourth_sum hm (fun j hj => act (hs j hj))
  have hd : discrepancy φ W i y ψ γ c f = fun z => T z (u z)-∑ j ∈ Finset.range n, Y j z := by
    funext z
    rw [discrepancy,← ContinuousLinearMap.smul_apply,he,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sum_apply]
  rw [hd]
  have hi := (measurable_operator_apply_random _ ht.meas hu).sub
    (Finset.measurable_sum _ fun j hj => hm j (Finset.mem_range.mp hj))
  refine ((act ht).combine hh hi (fun z => norm_sub_le _ _)).price ?_
  have hl := mul_le_mul_of_nonneg_right ((add_le_add hb hc).trans_eq (add_halves _))
    (sq_nonneg ‖f‖)
  exact le_trans (le_of_eq (by ring)) hl

structure Joint (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (y : Contact Ω δ) (γ c A V F₀ J : ℝ) : Prop where
  core : Controlled φ W i y γ c A V J
  side : Free ψ W i y γ A F₀
  other : ∀ f, Fourth P (discrepancy φ W i y ψ γ c f) (A^4*‖f‖^2)

def unpaid (J V : ℝ) := 2*(1+J^2*V)
def jointPrice (J V F₀ : ℝ) := 2*(64*V*F₀+unpaid J F₀)

theorem shift_price (h : Controlled φ W i y γ c A V J)
    (hs : Free ψ W i y γ A F₀) (f : H) {X : Ω → H} (hh : Fourth P X (A^4*‖f‖^2))
    (hm : Measurable X) :
    Fourth P (fun z => X z - drift y c (wave ψ W i y γ f z)) (unpaid J F₀*A^3*‖f‖^2) := by
  have hd := (drift y c).continuous.measurable.comp (wave_meas ψ W i y γ f)
  have hc := (hs.first f).image hd (mul_nonneg h.nn h.pos) (fun z => by
    change ‖drift y c _‖ ≤ _
    rw [drift_norm]
    exact mul_le_mul_of_nonneg_right h.mass (norm_nonneg _))
  refine (hh.combine hc (hm.sub hd) (fun z => norm_sub_le _ _)).price ?_
  have hi : A^4 ≤ A^3 := pow_le_pow_of_le_one h.pos h.small (by decide)
  unfold unpaid
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg ‖f‖)]

variable (h : Joint φ ψ W i y γ c A V F₀ J)
include h

theorem Joint.missing (f : H) :
    Fourth P (Touch.missing φ W i y γ c f) (unpaid J V*A^3*‖f‖^2) := by
  have he := shift_price h.core h.core.toFree f (h.core.extra f) (changed_meas φ W i y γ c f)
  simpa only [funext (missing_eq φ W i y γ c f)] using he

theorem Joint.mixed (f : H) :
    Fourth P (Touch.mixed φ W i y ψ γ f) (jointPrice J V F₀*A^2*‖f‖^2) := by
  let U z := source ψ W i y.S γ z (wave φ W i y γ f z)
  let V₁ z := source φ W i y.S γ z (wave ψ W i y γ f z)
  have hm : Measurable U := measurable_operator_apply_random _ h.side.raw.meas
    (wave_meas φ W i y γ f)
  have hn : Measurable V₁ := measurable_operator_apply_random _ h.core.raw.meas
    (wave_meas ψ W i y γ f)
  have ht := (h.core.toFree.second h.side.raw f).combine (h.side.second h.core.raw f)
    (hm.add hn) (fun z => norm_add_le _ _)
  have h₀ := discrepancy_meas φ W i y ψ γ c f
  have hd := shift_price h.core h.side f (h.other f) h₀
  have hv := h₀.sub ((drift y c).continuous.measurable.comp (wave_meas ψ W i y γ f))
  rw [funext (mixed_eq φ W i y ψ γ c f)]
  refine (ht.combine hd ((hm.add hn).add hv) (fun z => norm_add_le _ _)).price ?_
  have hi : A^3 ≤ A^2 := pow_le_pow_of_le_one h.core.pos h.core.small (by decide)
  have hh := h.side.cost
  have hu : 0 ≤ unpaid J F₀ := by unfold unpaid;positivity
  unfold jointPrice
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hu) (sq_nonneg ‖f‖)]

end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

