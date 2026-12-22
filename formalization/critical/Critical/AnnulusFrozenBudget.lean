import Critical.AnnulusFrozenPriceStep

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
local instance annulusFrozenBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {D : ℕ} {u v A h : ℝ} {Z : (ℕ → Ω) → ℝ}

/-- The two last entries separately account for already coded errors
and for newly made approximations on the original probability space. -/
def Bill (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ρ a b r u : ℝ) (X : (ℕ → Ω) → ℝ) :=
  Allowance W ρ 128 X (u*a) (u*b) (u*r) (u*r)

namespace Bill

theorem mono (hx : Bill W ρ a b r u X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hu : u ≤ v) : Bill W ρ a b r v X :=
  Allowance.mono hx (mul_le_mul_of_nonneg_right hu ha) (mul_le_mul_of_nonneg_right hu hb)
    (mul_le_mul_of_nonneg_right hu hr) (mul_le_mul_of_nonneg_right hu hr)

theorem major (hx : Bill W ρ a b r u X) (hz : ∀ᵐ z ∂ν₀, ‖Z z‖ ≤ ‖X z‖) :
    Bill W ρ a b r u Z := Allowance.major hx hz

theorem scale (hx : Bill W ρ a b r u X) (hv : 0 ≤ v) :
    Bill W ρ a b r (v*u) (fun z => v*‖X z‖) := by
  obtain ⟨F,Q,hF,hQ,he⟩ := hx
  unfold Bill
  simp only [mul_assoc]
  have hd := hQ.norm.scale v
  rw [Real.norm_of_nonneg hv] at hd
  refine ⟨_,_,hF.norm.scale hv,hd,?_⟩
  filter_upwards [he] with z hz
  simp only [smul_eq_mul,norm_mul,norm_norm,Real.norm_of_nonneg hv]
  exact (mul_le_mul_of_nonneg_left hz hv).trans_eq (mul_add _ _ _)

theorem combine (hx : Bill W ρ a b r u X) (hy : Bill W ρ a b r u Y)
    (hz : ∀ᵐ z ∂ν₀, ‖Z z‖ ≤ ‖X z‖ + ‖Y z‖) : Bill W ρ a b r (2*u) Z := by
  obtain ⟨F,Q,hF,hQ,he⟩ := hx
  obtain ⟨G,T,hG,hT,hf⟩ := hy
  have hh := hF.norm.add (by decide) hG.norm
  have hd := hQ.norm.add hT.norm (by decide)
  simp only [max_self,← two_mul] at hh hd
  unfold Bill
  simp only [mul_assoc]
  refine ⟨_,_,hh,hd,?_⟩
  filter_upwards [hz,he,hf] with z hz hq ht
  simp only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact hz.trans ((add_le_add hq ht).trans_eq (by ring))

theorem motion (hA : 4 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hu : 1 ≤ u)
    (hx : Allowance W ρ 128 X (A^(4*D+15)*(u*a)) (A^(4*D+15)*(u*b))
      (A^(4*D+15)*(u*r+u*r)+r) r) :
    Bill W ρ a b r (A^(4*D+16)*u) X := by
  have ht := zero_lt_one.trans_le hu
  have hl : 1 ≤ A^(4*D+15) := one_le_pow₀ (by linarith)
  have he : A^(4*D+15) ≤ A^(4*D+16) := pow_le_pow_right₀ (by linarith) (by omega)
  have hz : r ≤ A^(4*D+15)*(u*r) :=
    (le_mul_of_one_le_left hr hu).trans (le_mul_of_one_le_left (by positivity) hl)
  unfold Bill
  rw [mul_assoc,mul_assoc _ u b,mul_assoc _ u r]
  refine hx.mono (mul_le_mul_of_nonneg_right he (by positivity))
    (mul_le_mul_of_nonneg_right he (by positivity)) ?_
    (hz.trans (mul_le_mul_of_nonneg_right he (by positivity)))
  rw [pow_succ A (4*D+15)]
  nlinarith only [hz,mul_le_mul_of_nonneg_right hA
    (show 0 ≤ A^(4*D+15)*(u*r) from mul_nonneg (zero_le_one.trans hl) (by positivity)),
    hr]

end Bill

end Pieces
end Critical.Tangent.Even
