import PaperAlignment.MajFubini
import PaperAlignment.MajConditional

/-! The local approximation inequality following the one-ball lemma. -/
noncomputable section
namespace Critical.Majorant.Resampling
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

variable {α Ω : Type} [m₀ : MeasurableSpace α] [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {μ : Measure α}

variable (U : Reveal) (W) {F : Pieces.Tape → H}


variable {W} [IsProbabilityMeasure μ] {p : ℝ}

theorem refresh_lp {g : α → Pieces.Tape}
    (hg : MeasurePreserving g μ (tapeLaw W)) (hp : 1 ≤ p)
    (hf : StronglyMeasurable F) (hi : MemLp F (ENNReal.ofReal p) (tapeLaw W)) :
    eLpNorm ((F ∘ g) - μ[(F ∘ g) | U.info g]) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun z : α × Pieces.Tape => F (g z.1) - F (U.splice (g z.1,z.2)))
        (ENNReal.ofReal p) (μ.prod (tapeLaw W)) := by
  let Z (z : α × Pieces.Tape) := U.splice (g z.1,z.2)
  have hz : MeasurePreserving Z (μ.prod (tapeLaw W)) (tapeLaw W) :=
    (U.refresh W).law.comp (hg.prod (MeasurePreserving.id _))
  have hfst : MeasurePreserving Prod.fst (μ.prod (tapeLaw W)) μ :=
    ⟨measurable_fst,by simp⟩
  let D (z : α × Pieces.Tape) := F (g z.1) - F (Z z)
  have hm : StronglyMeasurable D :=
    (hf.comp_measurable (hg.measurable.comp measurable_fst)).sub (hf.comp_measurable hz.measurable)
  have hk : MemLp D (ENNReal.ofReal p) (μ.prod (tapeLaw W)) :=
    (hi.comp_measurePreserving (hg.comp hfst)).sub (hi.comp_measurePreserving hz)
  have h₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have ha := condition U hg hf (hi.integrable h₁)
  have hb : Integrable (fun z => F (Z z)) (μ.prod (tapeLaw W)) :=
    (hi.comp_measurePreserving hz).integrable h₁
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (integrate_le hp hm hk)
  filter_upwards [ha,hb.prod_right_ae] with x hx hd
  change F (g x) - μ[fun z => F (g z) | U.info g] x =
    ∫ d, F (g x) - F (Z (x,d)) ∂tapeLaw W
  rw [← hx,integral_sub (integrable_const _) hd,integral_const]
  simp [Measure.real,average,Z]

#print axioms refresh_lp
end Critical.Majorant.Resampling
