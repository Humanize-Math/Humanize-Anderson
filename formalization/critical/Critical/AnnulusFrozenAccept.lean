import Critical.AnnulusFrozenExcess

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
local instance annulusFrozenAcceptInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Critical.Sampling
namespace Allowance

private theorem fixed_integrable {E : Type} [MeasurableSpace E] {S : (ℕ → Ω) → E}
    (u : Rebuild ν₀ S) (hx : Measurable X) (hb : ∀ z, |X z| ≤ B)
    (x : E) : Integrable (fun t => X (u.restore (x,t))) coin :=
  (integrable_const B).mono' ((hx.comp u.law.measurable).comp
    measurable_prodMk_left).aestronglyMeasurable (.of_forall fun t => by
      simpa only [Real.norm_eq_abs] using hb (u.restore (x,t)))

open scoped ScoreNoise ContinuousMap
local instance annulusFrozenAcceptSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenAcceptBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

/-- After conditioning, even the approximation error on the original
domain has a code in the Gaussian coordinates. -/
theorem visible {δ : ℝ} {n : ℕ} (j : Fin n → Channel)
    (h : Allowance W ρ 128 X a b r δ)
    (u : Rebuild ν₀ (Raw.full W j)) (hx : Measurable X) (hb : ∀ z, |X z| ≤ B) :
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z a b (r+δ) ∧
      ∀ᵐ z ∂ν₀, ‖u.average X (Raw.full W j z)‖ ≤ ‖Z (project W z)‖ := by
  obtain ⟨F,Y,hF,hy,hy',hq,hd⟩ := h.clip hx hb
  obtain ⟨G,hG,hg⟩ := hF.visible j u hy hy' (.of_forall hq)
  obtain ⟨v⟩ := realize (Raw.full_test W j)
  let R (x : Tape) := u.average (fun z => X z-Y z) (v.read x)
  have hr : Measurable R :=
    (((hx.sub hy).comp u.law.measurable).stronglyMeasurable.integral_prod_right'
      (ν:=coin)).measurable.comp v.meas
  have he : Bound (tapeLaw W) 128 R δ := restore_bound u v (by decide) hd
  refine ⟨_,hG.norm.pad (by decide) hr.norm he.norm,?_⟩
  filter_upwards [hg,v.version] with z hz hu
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine le_trans ?_ (add_le_add hz le_rfl)
  unfold R
  rw [hu,Rebuild.average,Rebuild.average,Rebuild.average,
    integral_sub (fixed_integrable u hx hb _) (fixed_integrable u hy hy' _)]
  rw [add_comm]
  exact sub_le_iff_le_add.mp (norm_sub_norm_le _ _)
end Allowance

end Pieces
end Critical.Tangent.Even
