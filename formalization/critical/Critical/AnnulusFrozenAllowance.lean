import Critical.AnnulusFrozenScanned
import Critical.AnnulusFrozenAverages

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
local instance annulusFrozenAllowanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {δ : ℝ}

/-- The decomposition before the next Gaussian projection. The last cost
is on the original space and can absorb finite-approximation errors. -/
def Allowance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ρ : ℝ) (p : ℕ) (X : (ℕ → Ω) → ℝ) (a b r δ : ℝ) : Prop :=
  ∃ (F : Tape → ℝ) (D : (ℕ → Ω) → ℝ), RawMajor W ρ p F a b r ∧
    Bound ν₀ p D δ ∧ ∀ᵐ z ∂ν₀, ‖X z‖ ≤ ‖F (project W z)‖ + ‖D z‖

namespace Allowance

theorem of_raw {F : Tape → ℝ} (h : RawMajor W ρ p F a b r)
    (hx : ∀ᵐ z ∂ν₀, ‖X z‖ ≤ ‖F (project W z)‖) : Allowance W ρ p X a b r 0 :=
  ⟨F,fun _ => 0,h,Bound.zero,hx.mono fun _ hz => hz.trans (le_add_of_nonneg_right (norm_nonneg _))⟩

theorem major (h : Allowance W ρ p X a b r δ)
    (hv : ∀ᵐ z ∂ν₀, ‖Y z‖ ≤ ‖X z‖) : Allowance W ρ p Y a b r δ := by
  obtain ⟨F,D,hF,hD,he⟩ := h
  exact ⟨F,D,hF,hD,(hv.and he).mono fun _ hz => hz.1.trans hz.2⟩

theorem pieces (h : Allowance W ρ p X a b r δ) (hp : p ≠ 0) :
    Pieces W ρ p X a b (r+δ) := by
  obtain ⟨F,D,hF,hD,he⟩ := h
  obtain ⟨Λ,m,π,Z,R,hZ,hz,hl,h₁,h₂,hR,ht⟩ := hF.pieces
  refine ⟨Λ,m,π,Z,fun z => R z + ‖D z‖,hZ,hz,hl,h₁,h₂,hR.add hD.norm hp,?_⟩
  filter_upwards [he,ht] with z hq hu
  rw [← add_assoc]
  exact hq.trans (add_le_add hu le_rfl)

theorem bound (h : Allowance W ρ p X a b r δ) (hp : p ≠ 0) (hm : Measurable X) :
    Bound ν₀ p X ((a+r)+δ) := by
  obtain ⟨F,D,hF,hD,he⟩ := h
  have hh := ((hF.norm.bound hp).lift _ (project_law W)).add hD.norm hp
  exact hh.major hm.aestronglyMeasurable (he.mono fun _ hz => hz.trans
    ((le_abs_self _).trans (Real.norm_eq_abs _).ge))

end Allowance

end Pieces
end Critical.Tangent.Even
