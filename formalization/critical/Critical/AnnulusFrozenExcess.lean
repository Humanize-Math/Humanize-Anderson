import Critical.AnnulusFrozenOffset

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
local instance annulusFrozenExcessInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Critical.Sampling
namespace Allowance

theorem clip {δ : ℝ} (h : Allowance W ρ p X a b r δ)
    (hx : Measurable X) (hb : ∀ z, |X z| ≤ B) :
    ∃ (F : Tape → ℝ) (Y : (ℕ → Ω) → ℝ), RawMajor W ρ p F a b r ∧ Measurable Y ∧
      (∀ z, |Y z| ≤ B) ∧ (∀ z, ‖Y z‖ ≤ ‖F (project W z)‖) ∧
      Bound ν₀ p (fun z => X z-Y z) δ := by
  obtain ⟨F,D,hF,hD,hq⟩ := h
  let G (z : ℕ → Ω) := ‖F (project W z)‖
  let Y (z) := max (-G z) (min (G z) (X z))
  have hg : Measurable G := (hF.1.comp (project_meas W)).norm
  have hn (z) : 0 ≤ G z := norm_nonneg _
  have hy : Measurable Y := hg.neg.max (hg.min hx)
  refine ⟨F,Y,hF,hy,?_,?_,hD.major (hx.sub hy).aestronglyMeasurable ?_⟩
  · intro z
    have hu := abs_le.mp (hb z)
    refine abs_le.mpr ⟨le_max_of_le_right (le_min ?_ hu.1),max_le ?_ ((min_le_right _ _).trans hu.2)⟩
    · exact (neg_nonpos.mpr ((abs_nonneg _).trans (hb z))).trans (hn z)
    · exact (neg_nonpos.mpr (hn z)).trans ((abs_nonneg _).trans (hb z))
  · intro z
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (hn z)) (min_le_left _ _)⟩
  filter_upwards [hq] with z hz
  change ‖X z‖ ≤ G z + ‖D z‖ at hz
  rw [Real.norm_eq_abs,abs_le] at hz
  rw [Real.norm_eq_abs,abs_le]
  dsimp only [Y]
  constructor
  · rw [le_sub_iff_add_le,← le_sub_iff_add_le']
    exact max_le (by linarith [hz.1]) ((min_le_right _ _).trans (by linarith [norm_nonneg (D z)]))
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  exact le_max_of_le_right (le_min (by linarith [hz.2]) (sub_le_self _ (norm_nonneg _)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : (ℕ → Ω) → E}

theorem restore_bound (u : Rebuild ν₀ S) (v : Realizer W S) (hp : p ≠ 0)
    (h : Bound ν₀ p X B) :
    Bound (tapeLaw W) p (fun x => u.average X (v.read x)) B := by
  have hu : MeasurePreserving v.read (tapeLaw W) ((ν₀).map S) := by
    refine ⟨v.meas,?_⟩
    rw [tapeLaw,Measure.map_map v.meas (project_meas W)]
    exact Measure.map_congr v.version
  have ht := u.law.comp (hu.prod (MeasurePreserving.id coin))
  exact (h.lift _ ht).avg hp

end Allowance

end Pieces
end Critical.Tangent.Even
