import Critical.TangentThirdPhysical

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3CrudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3CrudeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable (h : Tuning P S Λ y t w D L κ)
  (hf : Stain φ W i S Λ π y.S γ) (hg : Stain ψ W i S Λ π' y.S γ)

include h

include hf in
theorem Tuning.free_surface :
    Surface P S Λ F₀ t w D κ 80 900 := by
  refine (h.first hf).last.surface h.large ?_ ?_
  · intro f g
    exact (innerSL ℂ f).measurable.comp (free_meas φ W i γ g)
  intro z
  rw [← h.time]
  have hn := h.arrange.bulk.one z
  exact (hf.major z).trans ((le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (sq_nonneg _)
      (((Scale.one h.arrange.big).widen (by decide : (0:ℤ) ≤ 79)).le)))

include hf hg in
theorem Tuning.reach_pair (f g : H) :
    Measurable (slab (reached T₀ F₀ K₀) f g) ∧
    ∀ z, w^2*‖reached T₀ F₀ K₀ z‖ ≤ Λ z^2 := by
  constructor
  · exact (innerSL ℂ f).measurable.comp
      (measurable_operator_apply_random _ (free_meas ψ W i γ) (wave_meas φ W i y γ g))
  intro z
  unfold reached
  have hk : ‖K₀‖ ≤ y.S := torusFourierMultiplier_norm_le _ _ _
  rw [← h.time]
  have hs := y.positive
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _))) (norm_nonneg _))) hs.le).trans ?_
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul (hg.major z) (hf.major z) (by positivity) (h.arrange.bulk.nonneg z)).trans_eq
      (sq _).symm)

include hf hg in
theorem Tuning.direct_surface :
    Surface P S Λ (reached T₀ F₀ K₀) t w D κ 80 900 ∧
    Surface P S Λ (reached T₀ F₀ K₀ + reached F₀ T₀ K₀) t w D κ 80 900 := by
  have hc : 2 ≤ t^(79:ℤ) := ((Scale.fixed h.arrange.big (by norm_num : (0:ℝ) ≤ 2)
    h.arrange.big).widen (by decide : (1:ℤ) ≤ 79)).le
  have h₁ := h.reach_pair hf hg
  have h₂ := h.reach_pair hg hf
  constructor
  · exact (h.reach hf hg).last.surface h.large (fun f g => (h₁ f g).1) (fun z =>
      ((h₁ 0 0).2 z).trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_two.trans hc)))
  refine (h.both hf hg).surface h.large ?_ ?_
  · intro f g
    have hh := (h₁ f g).1.add (h₂ f g).1
    unfold slab at hh ⊢
    simpa only [Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right] using hh
  intro z
  rw [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add ((h₁ 0 0).2 z) ((h₂ 0 0).2 z)).trans (by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
