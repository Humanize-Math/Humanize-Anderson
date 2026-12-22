import Critical.AnnulusFrozenOU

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
local instance annulusFrozenObserveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical.Local
variable {F G : Tape → ℝ}

theorem RawMajor.single {x : UnitTorus} (hm : Measurable F) (hg : Measurable G)
    (hl : Localized (Metric.closedBall x ρ) G)
    (ha : Bound (tapeLaw W) p G a) (hb : Bound (tapeLaw W) (2*p) G b)
    (hc : Bound (tapeLaw W) p (fun z => F z-G z) r) :
    RawMajor W ρ p F a b r := by
  let π : ProbabilityMeasure Unit := ⟨Measure.dirac (),inferInstance⟩
  refine ⟨hm,ha.pos,Unit,inferInstance,π,fun _ z => ‖G z‖,fun z => F z-G z,
    hm.sub hg,hg.norm.comp measurable_snd,fun _ _ => norm_nonneg _,
    fun _ => ⟨x,fun u v h => congrArg norm (hl u v h)⟩,fun _ => ha.norm,
    fun _ => hb.norm,hc,?_⟩
  filter_upwards with z
  rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  simpa only [add_sub_cancel] using norm_add_le (G z) (F z-G z)

namespace Reveal

variable (U : Reveal)

def change (F : Tape → ℝ) (z : Tape × Tape) := F z.1 - F (U.splice z)

theorem local_average {V : Set UnitTorus} (hv : ∀ i, U.region i ⊆ V) :
    Localized V (U.average W F) := by
  intro x y he
  rw [← U.average_front W x F,← U.average_front W y F]
  have hh : U.front x = U.front y := by
    funext j f
    apply he
    filter_upwards [U.part_inside j f] with z hz
    exact fun hn => hz (fun h => hn (hv j h))
  rw [hh]

theorem small_error (hp : p ≠ 0) (hi : Integrable F (tapeLaw W))
    (h : Bound ((tapeLaw W).prod (tapeLaw W)) p (U.change F) r) :
    Bound (tapeLaw W) p (fun z => F z - U.average W F z) r := by
  have hm := (((U.refresh W).law.integrable_comp hi.1).mpr hi).prod_right_ae
  have he : (fun z => ∫ d, U.change F (z,d) ∂tapeLaw W) =ᵐ[tapeLaw W]
      (fun z => F z - U.average W F z) := by
    filter_upwards [hm] with z hz
    have hu : Integrable (fun d => F (U.splice (z,d))) (tapeLaw W) := hz
    simp only [change,average,integral_sub (integrable_const _) hu,
      integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hh := h.avg hp
  exact hh.major (hh.measured.congr he) (he.mono fun _ h => (congrArg norm h.symm).le)

theorem localized_major {x : UnitTorus} (hp : p ≠ 0)
    (hv : ∀ i, U.region i ⊆ Metric.closedBall x ρ)
    (hf : Measurable F) (ha : Bound (tapeLaw W) p F a)
    (hb : Bound (tapeLaw W) (2*p) F b)
    (h : Bound ((tapeLaw W).prod (tapeLaw W)) p (U.change F) r) :
    RawMajor W ρ p F a b r := by
  have hm := (U.refresh W).law
  exact RawMajor.single hf (U.average_meas W hf) (U.local_average hv)
    ((ha.lift _ hm).avg hp) ((hb.lift _ hm).avg (by omega)) (U.small_error hp (ha.integral hp) h)

end Reveal
end Pieces
end Critical.Tangent.Even
