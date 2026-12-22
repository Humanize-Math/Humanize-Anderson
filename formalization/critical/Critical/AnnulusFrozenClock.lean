import Critical.AnnulusFrozenRotate
import Critical.AnnulusNorm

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
local instance annulusFrozenClockInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Turn

def clock : Measure ℝ := (ENNReal.ofReal stop)⁻¹ • arc

theorem stop_pos : 0 < stop := half_pos Real.pi_pos

instance clock_probability : IsProbabilityMeasure clock where
  measure_univ := by
    rw [clock,Measure.smul_apply,smul_eq_mul,arc,Measure.restrict_apply_univ,Real.volume_Ioc,
      sub_zero,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr stop_pos).ne' ENNReal.ofReal_ne_top]

theorem clock_prod (μ : Measure α) [IsFiniteMeasure μ] :
    μ.prod clock = (ENNReal.ofReal stop)⁻¹ • μ.prod arc := by
  ext s hs
  rw [Measure.prod_apply_symm hs,Measure.smul_apply,Measure.prod_apply_symm hs,clock,
    lintegral_smul_measure]

theorem arc_price (μ : Measure α) [IsFiniteMeasure μ] (F : α × ℝ → ℝ) :
    (∫ z, F z ∂μ.prod arc) = stop * ∫ z, F z ∂μ.prod clock := by
  rw [clock_prod,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal stop_pos.le,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ stop_pos.ne',one_mul]

private theorem mixed_time {D : Type} [MeasurableSpace D] (μ : Measure D)
    [IsProbabilityMeasure μ] (R : ℝ → D × D → D) (hm : Measurable (Function.uncurry R))
    (h : ∀ t, MeasurePreserving (R t) (μ.prod μ) μ) :
    MeasurePreserving (fun z : D × D × ℝ => R z.2.2 (z.1,z.2.1))
      (μ.prod (μ.prod clock)) μ := by
  have hh : MeasurePreserving Prod.snd (clock.prod μ) μ :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  have hu : MeasurePreserving (fun z : ℝ × D × D => (z.1,R z.1 z.2))
      (clock.prod (μ.prod μ)) (clock.prod μ) :=
    (MeasurePreserving.id clock).skew_product hm (.of_forall fun t => (h t).map_eq)
  exact hh.comp (hu.comp (Measure.measurePreserving_swap.comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ μ clock))))

def orbit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    Transform W ((tapeLaw W).prod clock) where
  act z := roll z.2.2 (z.1,z.2.1)
  law := mixed_time _ roll roll_measurable (fun t => (mehler W t).law)
  localize := fun h d => (mehler W d.2).localize h d.1

theorem RawMajor.orbit_root {F : Tape → ℝ} (h : RawMajor W ρ (2*p) F a b r)
    (hp : p ≠ 0) : Pieces W ρ (2*p)
      (fun z => stop * Real.sqrt (∫ d, ‖F (roll d.2 (project W z,d.1))‖^2
        ∂(tapeLaw W).prod clock)) (stop*a) (stop*b) (stop*r) := by
  simpa only [Real.norm_of_nonneg stop_pos.le] using
    (((orbit W).major hp h).pieces.scale stop)

end Pieces
end Critical.Tangent.Even
