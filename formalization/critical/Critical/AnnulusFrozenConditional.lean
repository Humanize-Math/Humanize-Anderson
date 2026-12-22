import Critical.AnnulusFrozenCondition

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
local instance annulusFrozenConditionalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

theorem abs_average [IsProbabilityMeasure μ] {F : α → ℝ}
    (hi : Integrable (fun z => ‖F z‖^2) μ) :
    ‖∫ z, F z ∂μ‖ ≤ root μ F := by
  by_cases h : Integrable F μ
  · have hh : (∫ z, ‖F z‖ ∂μ)^2 ≤ ∫ z, ‖F z‖^2 ∂μ :=
      (convexOn_pow 2).map_integral_le (continuous_id.pow 2).continuousOn
        isClosed_Ici (.of_forall fun _ => Set.mem_Ici.mpr (norm_nonneg _)) h.norm hi
    exact (norm_integral_le_integral_norm F).trans (Real.le_sqrt_of_sq_le hh)
  rw [integral_undef h,norm_zero]
  exact root_nn _

variable {F : Tape → ℝ}

theorem RawMajor.average (h : RawMajor W ρ (2*p) F a b r)
    (hp : p ≠ 0) (U : Reveal) : RawMajor W ρ (2*p) (U.average W F) a b r := by
  have hn := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp
  have ht := ((h.bound hn).limit (by omega : 2 ≤ 2*p)).lift _ (U.refresh W).law
  refine ((U.refresh W).major hp h).major (U.average_meas W h.1) ?_
  filter_upwards [(ht.mem.integrable_norm_pow (by decide)).prod_right_ae] with z hz
  rw [Real.norm_of_nonneg ((U.refresh W).smooth_nn _ _)]
  exact abs_average (F := fun u => F (U.splice (z,u))) hz

theorem RawMajor.conditional (h : RawMajor W ρ (2*p) F a b r)
    (hp : p ≠ 0) (U : Reveal) :
    Pieces W ρ (2*p) ((ν₀)[fun z => F (project W z) | U.info (project W)]) a b r := by
  refine (h.average hp U).pieces.major ?_
  filter_upwards [U.condition (project_law W) h.1
    ((h.bound (by omega)).integral (by omega))] with z hz
  exact (congrArg norm hz.symm).le

end Pieces
end Critical.Tangent.Even
