import Critical.AnnulusFrozenSquare

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenContractInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {Λ Δ : Type} [MeasurableSpace Λ] [MeasurableSpace Δ]
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure π] [IsProbabilityMeasure ξ]
  [IsProbabilityMeasure μ]

theorem root_contract {F : α × Δ → ℝ} (hp : p ≠ 0)
    (h : Bound (μ.prod ξ) (2*p) F B) :
    Bound μ (2*p) (fun z => root ξ (fun t => F (z,t))) B := by
  have hn := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp
  have hi := h.mem.integrable_norm_pow hn
  have hj := (h.limit (by omega : 2 ≤ 2*p)).mem.integrable_norm_pow (by decide)
  have he : AEStronglyMeasurable (fun z => root ξ (fun t => F (z,t))) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hj.1.integral_prod_right'
  have hu : ∀ᵐ z ∂μ, ‖root ξ (fun t => F (z,t))‖^(2*p) ≤
      ∫ t, ‖F (z,t)‖^(2*p) ∂ξ := by
    filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with z h₁ h₂
    simp_rw [pow_mul] at h₁
    rw [Real.norm_of_nonneg (root_nn _),pow_mul,root,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp_rw [pow_mul]
    exact (convexOn_pow p).map_integral_le (continuous_id.pow p).continuousOn
      isClosed_Ici (.of_forall fun _ => Set.mem_Ici.mpr (sq_nonneg _)) h₂ h₁
  have hg := hi.integral_prod_left.mono' (he.norm.pow (2*p)) (hu.mono fun _ hz => by
    rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hz)
  exact Bound.of_moment hn h.pos he hg ((integral_mono_ae hg hi.integral_prod_left hu).trans
    ((integral_prod _ hi).symm.le.trans (h.moment hn)))

theorem root_joint {X R : α × Δ → ℝ} {Y : Λ → α × Δ → ℝ}
    (hx : Measurable X) (hi : Integrable (fun z => ‖X z‖^2) (μ.prod ξ))
    (hr : Measurable R) (hj : Integrable (fun z => ‖R z‖^2) (μ.prod ξ))
    (hy : Measurable (Function.uncurry Y)) (hn : ∀ t z, 0 ≤ Y t z)
    (hk : Integrable (fun z : (α × Δ) × Λ => ‖Y z.2 z.1‖^2) ((μ.prod ξ).prod π))
    (hu : ∀ᵐ z ∂μ.prod ξ, ‖X z‖ ≤ (∫ t, Y t z ∂π) + ‖R z‖) :
    ∀ᵐ z ∂μ, root ξ (fun d => X (z,d)) ≤
      (∫ t, root ξ (fun d => Y t (z,d)) ∂π) + root ξ (fun d => R (z,d)) := by
  have hk' : Integrable
      (fun z : α × (Δ × Λ) => ‖Y z.2.2 (z.1,z.2.1)‖^2) (μ.prod (ξ.prod π)) := by
    exact ((MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ ξ π)).integrable_comp hk.1).mpr hk
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae,hk'.prod_right_ae,Measure.ae_ae_of_ae_prod hu]
    with z h₁ h₂ h₃ h₄
  exact root_minkowski (Y := fun t d => Y t (z,d))
    (hx.comp measurable_prodMk_left) h₁ (hr.comp measurable_prodMk_left) h₂
    (hy.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    (fun t d => hn t _) h₃.swap h₄

end Pieces
end Critical.Tangent.Even
