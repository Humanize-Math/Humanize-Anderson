import Critical.OriginTouchMixed

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchPriceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

variable {φ W i y ψ} {F₀ : ℝ} {a₁ a₂ : Ω → H}

theorem measurable_inner (h₁ : Measurable a₁) (h₂ : Measurable a₂) :
    Measurable (fun z => ⟪a₁ z,a₂ z⟫_ℂ) := by
  have hc : Continuous (fun p : H × H => ⟪p.1,p.2⟫_ℂ) := continuous_fst.inner continuous_snd
  exact hc.measurable.comp (h₁.prodMk h₂)

theorem measured_core (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
    (y : Contact Ω δ) (γ : ℝ) (f g : H) :
    Measurable (core W i y ψ γ f g) := by
  have hm (u : H) : Measurable (fun z => state y z u) := by
    simp_rw [state_eq ψ W i y γ]
    exact (lifted_meas ψ W i y γ u).add (rest_meas ψ W i y γ u)
  exact measurable_inner (hm f) (measurable_operator_apply_random _ (free_meas ψ W i γ) (hm g))

theorem measured_target (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
    (y : Contact Ω δ) (γ c : ℝ) (f g : H) :
    Measurable (target φ W i y ψ γ c f g) := by
  have hm (u : H) : Measurable (leading φ W i y γ c u) :=
    (measurable_operator_apply_random _ (free_meas φ W i γ) (wave_meas φ W i y γ u)).sub
      (measurable_const (a:=massDrift c u))
  have hl := measurable_inner (lifted_meas φ W i y γ f)
    (measurable_operator_apply_random _ (free_meas ψ W i γ) (lifted_meas φ W i y γ g))
  exact (hl.add (measurable_inner (hm f) (wave_meas ψ W i y γ g))).add
    (measurable_inner (wave_meas ψ W i y γ f) (hm g))

theorem pair_majorant (h₁ : Fourth P a₁ A) (h₂ : Fourth P a₂ B) {u : ℝ} (hu : 0 < u) :
    ∃ Z : Ω → ℝ, Modulation.Energy P Z (u⁻¹*A + u*B) ∧
      ∀ z, ‖⟪a₁ z,a₂ z⟫_ℂ‖ ≤ Z z := by
  refine ⟨_,(Modulation.Energy.scale h₁ (inv_nonneg.mpr hu.le)).add
    (Modulation.Energy.scale h₂ hu.le),?_⟩
  intro z
  refine (norm_inner_le_norm _ _).trans ?_
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add,mul_inv_cancel_left₀ hu.ne']
  nlinarith only [sq_nonneg (‖a₁ z‖-u*‖a₂ z‖),sq_nonneg (‖a₁ z‖+u*‖a₂ z‖)]

def restCost (δ V J : ℝ) := (δ⁻¹)^2*gapPrice V J

def partialCost (δ V F₀ J : ℝ) :=
  256*((unpaid J V + F₀) + (restCost δ V J + jointPrice J V F₀))

def pairCost (δ V F₀ J : ℝ) :=
  2*partialCost δ V F₀ J + 512*restCost δ V J + 1

variable (h : Joint φ ψ W i y γ c E V F₀ J)

include h in
theorem Joint.partial_bound (he : 0 < E) (hf : Probe w x f) (hg : Probe w x' g) :
    ∃ Z : Ω → ℝ, Modulation.Energy P Z (w^4*(partialCost δ V F₀ J*E^2)) ∧ ∀ z,
    ‖⟪Touch.missing φ W i y γ c f z,wave ψ W i y γ g z⟫_ℂ +
      ⟪rest φ W i y γ f z,Touch.mixed φ W i y ψ γ g z⟫_ℂ‖ ≤ Z z := by
  obtain ⟨X,hX,h₁⟩ := pair_majorant (h.missing f) (h.side.first g) he
  obtain ⟨Y,hY,h₂⟩ := pair_majorant (h.core.rest f) (h.mixed g) zero_lt_one
  have hh := hX.add hY
  refine ⟨fun z => X z+Y z,?_,fun z => (norm_add_le _ _).trans (add_le_add (h₁ z) (h₂ z))⟩
  have hp := h.core.cost
  have hq := h.side.cost
  have hv : 0 ≤ unpaid J V := by unfold unpaid;positivity
  have hu : 0 ≤ jointPrice J V F₀ := by unfold jointPrice unpaid;positivity
  have hd : 0 ≤ gapPrice V J := by unfold gapPrice;positivity
  have hl : E⁻¹*(unpaid J V*E^3*‖f‖^2) = unpaid J V*E^2*‖f‖^2 := by field_simp;ring
  rw [hl,inv_one,one_mul,one_mul] at hh
  refine ⟨by unfold partialCost restCost;positivity,hh.nn,hh.meas,hh.int,hh.bound.trans ?_⟩
  apply pow_le_pow_left₀ hh.pos
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) hf.size 2
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) hg.size 2
  unfold partialCost restCost
  linarith only [mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ (unpaid J V + (δ⁻¹)^2*gapPrice V J)*E^2),
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (F₀+jointPrice J V F₀)*E^2)]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

