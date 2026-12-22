import Critical.AnnulusFrozenBridge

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
local instance annulusFrozenVisibleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenVisibleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenVisibleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem RawMajor.visible {n : ℕ} (j : Fin n → Channel) {F : Tape → ℝ}
    (h : RawMajor W ρ 128 F a b r)
    (u : Rebuild ν₀ (Raw.full W j)) (hy : Measurable Y) (hb : ∀ z, |Y z| ≤ B)
    (hv : ∀ᵐ z ∂ν₀, ‖Y z‖ ≤ ‖F (project W z)‖) :
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z a b r ∧
      ∀ᵐ z ∂ν₀, ‖u.average Y (Raw.full W j z)‖ ≤ ‖Z (project W z)‖ := by
  let G (x : Tape) := ‖F x‖
  let U := Reveal.firstSlots n
  refine ⟨U.average W G,RawMajor.average (p:=64) h.norm (by decide) U,?_⟩
  have hI : Integrable G (tapeLaw W) :=
    (h.norm.bound (by decide)).mem.integrable (by norm_num)
  have he := conditional_record W j h.norm.1 hI
  have hY : Integrable Y ν₀ := (integrable_const B).mono' hy.aestronglyMeasurable
    (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
  have hG : Integrable (fun z => G (project W z)) ν₀ :=
    ((project_law W).integrable_comp hI.1).mpr hI
  have h₁ := condExp_mono (m := MeasurableSpace.comap (Raw.full W j) inferInstance) hY hG (hv.mono fun z hz => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hz))
  have h₂ := condExp_mono (m := MeasurableSpace.comap (Raw.full W j) inferInstance) hY.neg hG (hv.mono fun z hz => (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans hz))
  filter_upwards [conditional_coin u hy hb,he,h₁,h₂,condExp_neg (μ:=ν₀) Y (MeasurableSpace.comap (Raw.full W j) inferInstance)] with z hz hA hp hn hu
  rw [hz,Real.norm_eq_abs]
  rw [Real.norm_eq_abs,hA]
  refine le_trans (abs_le.mpr ⟨?_,hp⟩) (le_abs_self _)
  rw [hu] at hn
  exact neg_le.mp hn

end Pieces
end Critical.Tangent.Even
