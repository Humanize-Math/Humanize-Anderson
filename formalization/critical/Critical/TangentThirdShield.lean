import Critical.TangentThirdCells
import Critical.OriginTouchBulk

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ShieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ShieldTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem energy_indicator {Q : Set Ω} (hs : MeasurableSet Q)
    (hd : 0 ≤ D) (hz : (μ).real Q ≤ D^2) :
    Modulation.Energy P (Q.indicator fun _ => (1:ℝ)) D := by
  let f := Q.indicator (fun _ => (1:ℝ))
  have heq : (fun z => f z^2) = Q.indicator (fun _ => (1:ℝ)) := by
    ext z
    by_cases h : z ∈ Q <;> simp [f,h]
  refine ⟨hd, fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z,
    measurable_const.indicator hs,?_,?_⟩
  · rw [heq]
    exact (integrable_const _).indicator hs
  · rw [heq,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
    exact hz

open Touch

theorem Quart.shield {Q : Set Ω} (h : Bulk P Λ A)
    (hs : MeasurableSet Q) (hd : 0 ≤ D) (hz : (μ).real Q ≤ D^2)
    (hl : 0 < L) (hp : 0 ≤ t)
    (hm : Measurable X) (hb : ∀ z, ‖X z‖ ≤ B*Λ z^2)
    (hu : ∀ z ∉ Q, ‖X z‖ ≤ E)
    (hc : E^2 + B^2*(L^4*D + (L^2)⁻¹*A^12) ≤ t^2) :
    Quart P X t := by
  have he : Modulation.Energy P (fun _ => E^2) (E^2) :=
    ⟨sq_nonneg _,fun _ => sq_nonneg _,measurable_const,integrable_const _,by simp⟩
  have hf := ((energy_indicator hs hd hz).scale (by positivity : 0 ≤ L^4)).add
    (h.sixth.scale (by positivity : 0 ≤ (L^2)⁻¹))
  refine Quart.dom (he.add (hf.scale (sq_nonneg B))) hp hm hc ?_
  intro z
  have hn := h.nonneg z
  change ‖X z‖^2 ≤ E^2 + B^2*(L^4*Q.indicator (fun _ => (1:ℝ)) z + (L^2)⁻¹*Λ z^6)
  by_cases hx : z ∈ Q
  · rw [Set.indicator_of_mem hx,mul_one]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2).trans ?_
    rw [mul_pow,← pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg B))
      (le_add_of_nonneg_left (sq_nonneg _))
    rcases le_total (Λ z) L with hu|hu
    · exact (pow_le_pow_left₀ hn hu 4).trans (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hu 2)
      (by positivity : 0 ≤ Λ z^4)).trans_eq (by ring)
  rw [Set.indicator_of_not_mem hx]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hu z hx) 2).trans (le_add_of_nonneg_right
    (by positivity))

end Residual
end Critical.Trajectory.FirstContact.Outer
