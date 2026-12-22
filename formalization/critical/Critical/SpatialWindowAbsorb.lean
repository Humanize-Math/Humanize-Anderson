import Critical.AnnulusFrozenBudget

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
local instance spatialWindowAbsorbInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

/-- The extra high-moment cost is exponential with a fixed exponent,
uniformly in the physical block. No enlargement of the local radius occurs. -/
theorem flexible_absorb (d v : ℕ) :
    ∀ᶠ A : ℝ in atTop, ∀ {H σ : ℝ}, 0 ≤ H → 0 ≤ σ → σ ≤ Real.exp ((27/2)*A)*H →
    (∀ L : ℝ, σ*A^d*Real.exp (L*A) ≤ Real.exp ((L+14)*A)*H) ∧
    σ*A^d*Real.exp (-15*A)+σ*A^d*Real.exp (-15*A) ≤ (A^(36+v))⁻¹*H := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) (1/2) (by norm_num))
  have ht' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d+(36+v):ℕ):ℝ) (3/2)
    (by norm_num : (0:ℝ) < 3/2))
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds zero_lt_one),
    ht'.eventually (gt_mem_nhds (half_pos zero_lt_one))] with A hp ha hb
  intro H σ hh _ hs
  have he : A^d ≤ Real.exp ((1/2)*A) := by
    simp only [Real.rpow_natCast,neg_mul,Real.exp_neg] at ha
    exact (by simpa only [one_mul] using
      (mul_inv_le_iff₀ (Real.exp_pos ((1/2)*A))).mp ha.le)
  constructor
  · intro L
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hs he (by positivity) (by positivity))
      (Real.exp_pos _).le).trans_eq ?_
    rw [mul_right_comm _ H,mul_right_comm _ H,←Real.exp_add,←Real.exp_add]
    ring_nf
  · have hh' : 2*(A^(d+(36+v))*Real.exp (-((3/2)*A))) ≤ 1 := by
      simp only [Real.rpow_natCast,neg_mul] at hb
      linarith only [hb]
    rw [inv_mul_eq_div]
    refine (le_div_iff₀ (by positivity : 0 < A^(36+v))).mpr ?_
    refine le_trans (b:=((Real.exp ((27/2)*A)*H)*A^d*Real.exp (-15*A)+
      (Real.exp ((27/2)*A)*H)*A^d*Real.exp (-15*A))*A^(36+v)) ?_ ?_
    · gcongr
    refine le_trans (b:=(2*(A^(d+(36+v))*Real.exp (-((3/2)*A))))*H) (le_of_eq ?_)
      (mul_le_of_le_one_left hh hh')
    rw [show -((3/2)*A) = (27/2)*A + -15*A by ring,Real.exp_add,pow_add]
    ring


end Pieces
end Critical.Tangent.Even
