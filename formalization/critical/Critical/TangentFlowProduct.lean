import Critical.TangentFlowGuard


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowProductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {A B D : Ω → ℝ} {X Y Z : Random Ω} {U V : ℝ → Random Ω}
  {F G : I → Random Ω} {K L : ℝ}

namespace Curve
variable (h : Curve a t A U F) (k : Curve a t B V G)
include h k

theorem product :
    Curve a t (A*B) (fun u => U u * V u) (fun l => F l * V t + U t * G l) := by
  have eq : speed (fun u => U u * V u) t = speed U t * V t + U t * speed V t :=
    funext fun z => ((h.deriv z).mul (k.deriv z)).deriv
  refine ⟨h.value.mul k.value,?_,?_,fun l =>
    ((h.piece l).mul k.value).add (h.value.mul (k.piece l)),?_,?_⟩
  · rw [eq]
    exact (h.slope.mul k.value).add (h.value.mul k.slope)
  · obtain ⟨C,hc,h₀⟩ := h.around
    obtain ⟨D,hd,h₁⟩ := k.around
    refine ⟨2*(C*D),by positivity,?_⟩
    filter_upwards [h₀,h₁] with u hu hv
    refine ⟨hu.1.mul hv.1,fun z => ?_⟩
    obtain ⟨du,f₁,f₂⟩ := hu.2 z
    obtain ⟨dv,g₁,g₂⟩ := hv.2 z
    have hu' := mul_nonneg hc (h.value.positive z)
    have hv' := mul_nonneg hd (k.value.positive z)
    refine ⟨du.mul dv,?_,?_⟩
    · rw [Pi.mul_apply,Pi.mul_apply,norm_mul, mul_assoc 2, mul_mul_mul_comm C D]
      exact (mul_le_mul f₁ g₁ (norm_nonneg _) hu').trans
        (le_mul_of_one_le_left (mul_nonneg hu' hv') one_le_two)
    · have he : speed (fun u => U u * V u) u z = speed U u z * V u z + U u z * speed V u z :=
        (du.hasDerivAt.mul dv.hasDerivAt).deriv
      rw [he,Pi.mul_apply,mul_assoc 2,mul_mul_mul_comm C D,two_mul]
      exact (norm_add_le _ _).trans (add_le_add (by rw [norm_mul];exact mul_le_mul f₂ g₁ (norm_nonneg _) hu')
        (by rw [norm_mul];exact mul_le_mul f₁ g₂ (norm_nonneg _) hu'))
  · intro z
    rw [eq,Pi.add_apply,Pi.mul_apply,Pi.mul_apply]
    exact (((h.series z).mul_right (V t z)).add ((k.series z).mul_left (U t z))).congr_fun
      (fun l => by simp only [Pi.mul_apply,Pi.add_apply];ring)
  obtain ⟨p,hp,hp',h₀⟩ := h.costs
  obtain ⟨q,hq,hq',h₁⟩ := k.costs
  obtain ⟨C,hc,hf⟩ := h.value.bound
  obtain ⟨D,hd,hg⟩ := k.value.bound
  refine ⟨fun l => p l * D + C*q l,(hp.mul_right _).add (hq.mul_left _),
    fun l => add_nonneg (mul_nonneg (hp' l) hd) (mul_nonneg hc (hq' l)),fun l z => ?_⟩
  simp only [Pi.add_apply,Pi.mul_apply,mul_add,add_mul]
  rw [← mul_assoc,mul_left_comm _ (U t z),mul_mul_mul_comm (p l) D,
    mul_mul_mul_comm C (q l)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (h₀ l z) (hg z) (norm_nonneg _) (mul_nonneg (hp' l) (h.value.positive z))
  rw [norm_mul]
  exact mul_le_mul (hf z) (h₁ l z) (norm_nonneg _) (mul_nonneg hc (h.value.positive z))

theorem pair_trace (ha : Integrable A μ) (hb : Integrable B μ) (hab : Integrable (A*B) μ) :
    Trace a t (fun s => pair μ (U s) (V s))
      (fun l => pair μ (F l) (V t) + pair μ (U t) (G l)) := by
  refine (((h.product k).mean hab).sub ((h.mean ha).mul (k.mean hb))).congr ?_
  intro l
  have hp := ((h.piece l).mul k.value).integrable hab
  have hq := (h.value.mul (k.piece l)).integrable hab
  simp only [pair,avg,Pi.add_apply,integral_add hp hq]
  ring

end Curve

end Critical.Tangent.Cubic
