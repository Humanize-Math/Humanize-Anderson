import PaperAlignment.PowerDrop

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenMixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Powers Moment
variable (d : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

namespace Moment
private theorem choose_mix : ∃ K : ℝ, 0 < K ∧
    ∀ x y : ℂ, ‖x+y‖^(order d) ≤ 2*‖x‖^(order d)+K*‖y‖^(order d) := by
  have hc : Continuous (fun t : ℝ => (1+t)^(order d)) := by fun_prop
  have he := (hc.continuousAt (x := 0)).eventually
    (gt_mem_nhds (show (1+(0:ℝ))^(order d) < 2 by simp))
  obtain ⟨v,hv,hv'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds he)).exists
  refine ⟨(1+v⁻¹)^(order d),by positivity,?_⟩
  intro x y
  rcases le_total ‖y‖ (v*‖x‖) with h | h
  · have hh : ‖x+y‖ ≤ (1+v)*‖x‖ := by linarith only [norm_add_le x y,h]
    have hp := pow_le_pow_left₀ (norm_nonneg _) hh (order d)
    rw [mul_pow] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_right hv'.le (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hh : ‖x+y‖ ≤ (1+v⁻¹)*‖y‖ := by
    have hu := (le_inv_mul_iff₀ hv).mpr h
    linarith only [norm_add_le x y,hu]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh (order d)).trans ?_
  rw [mul_pow]
  exact le_add_of_nonneg_left (by positivity)

def mix (d : ℕ) := (choose_mix d).choose
theorem mix_pos : 0 < Moment.mix d := (choose_mix d).choose_spec.1
theorem convexEven_mix (x y : ℂ) :
    ‖x+y‖^(order d) ≤ 2*‖x‖^(order d)+Moment.mix d*‖y‖^(order d) :=
  (choose_mix d).choose_spec.2 x y
end Moment
variable (μ f g)

theorem massEven_mix : massP (order d) (f+g) ≤ 2*massP (order d) f+Moment.mix d*massP (order d) g := by
  unfold massP
  have h₁ : Integrable (fun x => ‖f x‖^(order d)) ν := ci (by fun_prop)
  have h₂ : Integrable (fun x => ‖g x‖^(order d)) ν := ci (by fun_prop)
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (h₁.const_mul _) (h₂.const_mul _)]
  exact integral_mono (ci (by fun_prop)) ((h₁.const_mul _).add (h₂.const_mul _))
    (fun x => convexEven_mix d _ _)

local notation "μ₀" => (μ : Measure UnitTorus)

theorem oscEven_integrable :
    Integrable (fun z => massP (order d) (translate z f - average μ f)) μ₀ := by
  have he : Integrable (fun p : UnitTorus × UnitTorus =>
      ‖f (p.2-p.1) - average μ f p.2‖^(order d)) ((μ₀).prod ν) := ci (by fun_prop)
  exact he.integral_prod_left

theorem oscEven_mix : oscEven d μ (f+g) ≤ 2*oscEven d μ f+Moment.mix d*oscEven d μ g := by
  unfold oscEven
  have h₁ := oscEven_integrable d μ f
  have h₂ := oscEven_integrable d μ g
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (h₁.const_mul _) (h₂.const_mul _)]
  refine integral_mono (oscEven_integrable d _ _) ((h₁.const_mul _).add (h₂.const_mul _)) ?_
  intro z
  have ht : translate z (f+g) = translate z f + translate z g := rfl
  change massP (order d) (translate z (f+g) - average μ (f+g)) ≤ _
  rw [ht,avg_add,add_sub_add_comm]
  exact massEven_mix d _ _

end Critical.Shield.Spatial.Quartic


