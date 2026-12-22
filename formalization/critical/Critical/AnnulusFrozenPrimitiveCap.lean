import Critical.AnnulusFrozenActual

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
local instance annulusFrozenPrimitiveCapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenPrimitiveCapSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenPrimitiveCapBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A : ℝ}

def primitiveCap (A : ℝ) := stop * (Real.exp (10*A) + Real.exp (10*A))

theorem primitiveCap_nn (A : ℝ) : 0 ≤ primitiveCap A :=
  mul_nonneg stop_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem primitive_cap (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {j : Fin n → Channel} (v : Raw.Readings j Γ I A) (d : Channel.Stencil Γ I n A)
    (i : I) (t : Γ) :
    ∀ᵐ z ∂ν₀, ‖(v.motion W d).primitive t i z‖ ≤ primitiveCap A := by
  let L := Raw.localField W j (d.region i t)
  let c := Raw.local_test W j (d.region i t)
  let Y := v.F W d i t
  have hm : Measurable Y := (v.measured_F W d i).comp measurable_prodMk_left
  letI : IsProbabilityMeasure ((ν₀).map L) := isProbabilityMeasure_map c.measured.aemeasurable
  let b := Classical.choice (c.have_fresh W (Raw.local_square W j (d.region i t)))
  obtain ⟨u⟩ := realize c
  filter_upwards [fresh_orbit u hm c.measured b,(v.realize W d).identity i t] with z hz ht
  change ‖(v.realize W d).U i t z‖ ≤ _
  rw [ht]
  change ‖d.region i t (b.potential Y (L z))‖ ≤ _
  rw [(d.region i t).norm_map]
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ stop_nonneg)
  let D := Real.exp (10*A) + Real.exp (10*A)
  let μ' := (tapeLaw W).prod clock
  let F (p : Tape × ℝ) := ‖Y (u.read (roll p.2 (project W z,p.1)))‖^2
  have he (p : Tape × ℝ) : ‖F p‖ ≤ D^2 := by
    rw [Real.norm_of_nonneg (show 0 ≤ F p from sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (v.bound_F W d i t _) _
  change Real.sqrt (∫ p, F p ∂μ') ≤ D
  refine (Real.sqrt_le_iff).mpr ⟨by unfold D; positivity,?_⟩
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const
      (μ := μ') (.of_forall he)).trans ?_)
  simp [measureReal_def]

end Pieces
end Critical.Tangent.Even
