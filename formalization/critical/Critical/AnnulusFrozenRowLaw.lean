import Critical.AnnulusFrozenLocalLaw
import Critical.AnnulusAtlasRead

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
local instance annulusFrozenRowLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {S T : (ℕ → Ω) → E} {g : E → ℝ} {F : Tape → ℝ}

def fluctuation (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (F : Tape → ℝ) (x : Tape) := F x - ∫ z, F z ∂tapeLaw W

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Realizer.row (u : Realizer W S) (U : Reveal)
    (ht : ∀ᵐ z ∂(ν₀).prod (ν₀), u.read (U.splice (project W z.1,project W z.2)) =
      T z.1 + (S z.2-T z.2)) (hg : Measurable g)
    (hi : Integrable (g ∘ u.read) (tapeLaw W)) :
    ∀ᵐ z ∂ν₀, U.average W (fluctuation W (g ∘ u.read)) (project W z) =
      Conditional.center ν₀ S T g (T z) := by
  let G := g ∘ u.read
  have hm : Measurable G := hg.comp u.meas
  have he : (∫ x, G x ∂tapeLaw W) = ∫ z, g (S z) ∂ν₀ := by
    rw [tapeLaw,integral_map (project_meas W).aemeasurable hm.aestronglyMeasurable]
    exact integral_congr_ae (u.version.mono fun _ hz => congrArg g hz)
  have hc : Integrable (fun z : Tape × Tape => G (U.splice z)) ((tapeLaw W).prod (tapeLaw W)) :=
    ((U.refresh W).law.integrable_comp hi.1).mpr hi
  filter_upwards [Measure.ae_ae_of_ae_prod ht,
    (project_law W).quasiMeasurePreserving.ae hc.prod_right_ae] with z hz ht'
  change (∫ d, G (U.splice (project W z,d)) - (∫ x, G x ∂tapeLaw W) ∂tapeLaw W) =
    (∫ d, g (T z + (S d - T d)) ∂ν₀) - ∫ d, g (S d) ∂ν₀
  rw [integral_sub ht' (integrable_const _),integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,he]
  have hv : Measurable (fun d => G (U.splice (project W z,d))) :=
    hm.comp (U.splice_meas.comp measurable_prodMk_left)
  rw [tapeLaw,integral_map (project_meas W).aemeasurable hv.aestronglyMeasurable]
  exact congrArg (· - ∫ d, g (S d) ∂ν₀) (integral_congr_ae (hz.mono fun _ h => congrArg g h))

open scoped ScoreNoise ContinuousMap
local instance annulusFrozenRowLawSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenRowLawBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem RawMajor.row (h : RawMajor W ρ (2*p) F a b r) (hp : p ≠ 0)
    {j : Fin n → Channel} {w : Cylindrical.Local.Window n} (hw : w.OpenSlot)
    {G : Raw.Tape j → ℝ} (hg : Measurable G)
    (hv : ∀ᵐ z ∂ν₀, ‖G (Raw.full W j z)‖ ≤ ‖F (project W z)‖) :
    let T := Raw.localField W j (Cylindrical.Local.Window.includeNoise hw)
    ∃ Z : Tape → ℝ, RawMajor W ρ (2*p) Z (2*a) (2*b) (2*r) ∧
      ∀ᵐ z ∂ν₀, Z (project W z) = Conditional.center ν₀ (Raw.full W j) T G (T z) := by
  intro T
  obtain ⟨u⟩ := realize (Raw.full_test W j)
  have hr := h.composed u hg hv
  have hn : 2*p ≠ 0 := by omega
  exact ⟨_,(hr.center hn).average hp (Reveal.ofWindow w),
    u.row _ (u.local_field hw) hg ((hr.bound hn).integral hn)⟩

end Pieces
end Critical.Tangent.Even
