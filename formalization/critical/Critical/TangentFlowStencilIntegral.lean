import Critical.TangentFlowStencil


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowStencilIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

namespace Stencil

variable {Y : Ω → F}

theorem integrate_diff (hi : ∀ k, Integrable (fun z => Y z k) μ)
    (ds : List I) (k : I) :
    Integrable (fun z => iter ds (Y z) k) μ ∧
      (∫ z, iter ds (Y z) k ∂μ) = iter ds (fun i => ∫ z, Y z i ∂μ) k := by
  induction ds generalizing Y with
  | nil => exact ⟨hi k,rfl⟩
  | cons d ds ih =>
    have hh := ih (Y:=fun z => diff d (Y z)) (fun l => (hi (l+d)).sub (hi l))
    exact ⟨hh.1,hh.2.trans (by
      rw [iter]
      congr 2
      funext i
      exact integral_sub (hi (i+d)) (hi i))⟩

theorem integral {p : Ω → ℝ} (hs : 0 ≤ s)
    (hi : ∀ k, Integrable (fun z => Y z k) μ)
    (hp : Integrable p μ)
    (h : ∀ᵐ z ∂μ, Stencil s (p z) (Y z)) :
    Stencil s (∫ z, p z ∂μ) (fun i => ∫ z, Y z i ∂μ) := by
  refine ⟨integral_nonneg_of_ae (h.mono fun z hz => hz.positive),?_,?_,?_⟩
  · have hh := norm_integral_le_integral_norm (μ:=μ) (fun z => Y z 0)
    simp only [Real.norm_eq_abs] at hh
    refine (mul_le_mul_of_nonneg_left hh hs).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae ((hi 0).abs.const_mul _) hp (h.mono fun z hz => hz.value)
  · intro k hk
    have hj : Integrable (fun z => 2 * Y z 0 - Y z k) μ := ((hi 0).const_mul 2).sub (hi k)
    have hh := hj.sub (hi (-k))
    rw [← integral_const_mul,← integral_sub ((hi 0).const_mul _) (hi k),
      ← integral_sub hj (hi (-k))]
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hh.norm hp
      (h.mono fun z hz => (Real.norm_eq_abs _).le.trans (hz.second k hk)))
  intro ds hd k
  obtain ⟨hh,he⟩ := integrate_diff hi ds k
  rw [← he,← Real.norm_eq_abs,← integral_const_mul,← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hh.norm
    ((hp.const_mul s).mul_const _) (h.mono fun z hz =>
      (Real.norm_eq_abs _).le.trans (hz.fourth ds hd k)))

end Stencil

end Critical.Tangent.Cubic
