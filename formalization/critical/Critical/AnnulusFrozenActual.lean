import Critical.AnnulusFrozenRowLaw
import Critical.AnnulusAtlasMotion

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
local instance annulusFrozenActualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenActualSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenActualBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {F : Tape → ℝ} {n : ℕ}

theorem RawMajor.ou_major (h : RawMajor W ρ (2*p) F a b r) (hp : p ≠ 0)
    (j : Fin n → Channel) (l : RealTorusL2 →ₗᵢ[ℝ] Channel.Directions n)
    {G : Raw.Tape j → ℝ} (hg : Measurable G)
    (hv : ∀ᵐ z ∂ν₀, ‖G (Raw.localField W j l z)‖ ≤ ‖F (project W z)‖) :
    ∃ Z : Tape → ℝ, RawMajor W ρ (2*p) Z (stop*a) (stop*b) (stop*r) ∧
      ∀ᵐ z ∂ν₀, ‖Raw.primitive W j l G z‖ ≤ Z (project W z) := by
  let c := Raw.local_test W j l
  obtain ⟨u⟩ := realize c
  have he := h.composed u hg hv
  refine ⟨_,((orbit W).major hp he).scale stop_nonneg,?_⟩
  letI : IsProbabilityMeasure ((ν₀).map (Raw.localField W j l)) :=
    isProbabilityMeasure_map c.measured.aemeasurable
  let d := Classical.choice (c.have_fresh W (Raw.local_square W j l))
  filter_upwards [fresh_orbit u hg c.measured d] with z hz
  change ‖l (d.potential G (Raw.localField W j l z))‖ ≤ _
  rw [l.norm_map]
  exact hz

/-- The selected region includes all active levels. Its endpoint is
centered by integrating independently over the remaining inputs. -/
theorem RawMajor.motion {Γ I : Type} [MeasurableSpace Γ] {A : ℝ}
    (h : RawMajor W ρ (2*p) F a b r) (hp : p ≠ 0)
    {j : Fin (n+1) → Channel} (v : Raw.Readings j Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (i : I) (t : Γ)
    (hv : ∀ᵐ z ∂ν₀, ‖v.G i t (Raw.full W j z)‖ ≤ ‖F (project W z)‖) :
    let m := v.motion W (d.stencil n)
    ∃ Y U : Tape → ℝ, RawMajor W ρ (2*p) Y (2*a) (2*b) (2*r) ∧
      RawMajor W ρ (2*p) U (stop*(2*a)) (stop*(2*b)) (stop*(2*r)) ∧
      ∀ᵐ z ∂ν₀, m.localY t i z = Y (project W z) ∧ ‖m.primitive t i z‖ ≤ U (project W z) := by
  intro m
  have hm : Measurable (v.G i t) := (v.measured i).comp measurable_prodMk_left
  obtain ⟨Y,hY,he⟩ := h.row hp (Cylindrical.Local.tube_open n (d.level i)
    (d.center i t) (d.width i)) hm hv
  let e := d.stencil n
  let L := Raw.localField W j (e.region i t)
  have he' : ∀ᵐ z ∂ν₀, Y (project W z) = v.F W e i t (L z) := he
  have hf : Measurable (v.F W e i t) := (v.measured_F W e i).comp measurable_prodMk_left
  obtain ⟨U,hU,hg⟩ := hY.ou_major hp j (e.region i t) hf
    (he'.mono fun _ hz => (congrArg norm hz.symm).le)
  refine ⟨Y,U,hY,hU,?_⟩
  filter_upwards [he',hg,(v.realize W e).local_test i t,
    (v.realize W e).identity i t] with z hz hu ha hb
  exact ⟨ha.trans hz.symm,(congrArg norm hb).le.trans hu⟩

end Pieces
end Critical.Tangent.Even
