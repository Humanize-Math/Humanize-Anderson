import Critical.OriginTouchPrice

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchPairTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {φ W i y ψ} {F₀ : ℝ}

theorem source_norm (hY : ∀ z, y.S*‖freeNoise ψ W i γ z‖ ≤ Λ z) (z : Ω) :
    ‖source ψ W i y.S γ z‖ ≤ Λ z := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((mul_nonneg y.positive.le
    (norm_nonneg _)).trans (hY z)) ?_
  exact source_bound ψ W i y (hY z)

theorem Joint.pair (h : Joint φ ψ W i y γ c E V F₀ J)
    (hl : Bulk P Λ A) (hf : Frame y w B C κ) (hd : 0 ≤ D)
    (hr : Rapid (y.a.shortGreen y.s) w D κ)
    (hY : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z)
    (hZ : ∀ z, y.S*‖freeNoise ψ W i γ z‖ ≤ Λ z)
    (hc : Rare P (source ψ W i y.S γ) A w)
    (ht : (tailCost B C D δ)^2*(Real.exp (-(κ*A))*A^6 + A^6*(A^64)⁻¹) ≤ E^2)
    (he : 0 < E) (hp : Probe w x f) (hq : Probe w x' g) :
    RMS P (pricePair φ W i y ψ γ c f g) (w^2*(pairCost δ V F₀ J*E^2)) := by
  let R := rest φ W i y γ
  let Z (z : Ω) := ⟪R f z,freeNoise ψ W i γ z (R g z)⟫_ℂ
  have hw := hf.lower
  have hs := y.positive
  have hm : Measurable Z := measurable_inner (rest_meas φ W i y γ f)
    (measurable_operator_apply_random _ (free_meas ψ W i γ) (rest_meas φ W i y γ g))
  have hz (z) : w^2*‖Z z‖ = ‖⟪R f z,source ψ W i y.S γ z (R g z)⟫_ℂ‖ := by
    rw [source,ContinuousLinearMap.smul_apply,inner_smul_right,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hs.le,hf.time]
  have hb : RMS P Z (w^2*((512*restCost δ V J+1)*E^2)) := by
    refine interaction hl (tail_nn hf.cost hf.price hd y.pos)
      (tail_rest hl hf hd hr h.core.toFree hY hp)
      (tail_rest hl hf hd hr h.core.toFree hY hq)
      (source_norm hZ) hc (h.core.rest f) (h.core.rest g) hm hz hw ?_
    have h₀ := h.core.cost
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp.size 2)
        (pow_le_pow_left₀ (norm_nonneg _) hq.size 2))
      (by unfold gapPrice;positivity : 0 ≤ (δ⁻¹)^2*gapPrice V J*E^2)
    unfold restCost
    linarith only [hh,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ w^4)]
  obtain ⟨U,hu,h₁⟩ := h.partial_bound he hp hq
  obtain ⟨V₁,hv,h₂⟩ := h.partial_bound he hq hp
  have h₃ := hb.energy.scale hs.le
  refine second_of ((hu.add hv).add h₃)
    ((measured_core ψ W i y γ f g).sub (measured_target φ ψ W i y γ c f g)) ?_ hs ?_
  · intro z
    rw [← Real.norm_of_nonneg hs.le,← Complex.norm_real,← norm_mul,price_eq]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (h₁ z) ((Complex.norm_conj _).trans_le (h₂ z)))) ?_)
    rw [← hz z,← hf.time,Complex.norm_real,Real.norm_of_nonneg hs.le]
  · rw [hf.time]
    unfold pairCost
    exact le_of_eq (by ring)
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

