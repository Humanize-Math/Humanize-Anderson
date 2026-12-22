import Critical.AnnulusFrozenPotential
import Critical.AnnulusFrozenConditional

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
local instance annulusFrozenOUInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {J : RealTorusL2 →L[ℝ] E} {g : E → ℝ} {S : (ℕ → Ω) → E}
    {F : Tape → ℝ} {n : ℕ} {k : RealTorusL2 →ₗᵢ[ℝ] Channel.Directions n}

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem RawMajor.composed (h : RawMajor W ρ p F a b r)
    (u : Realizer W S) (hg : Measurable g)
    (hv : ∀ᵐ z ∂ν₀, ‖g (S z)‖ ≤ ‖F (project W z)‖) :
    RawMajor W ρ p (g ∘ u.read) a b r := by
  have hm := hg.comp u.meas
  refine h.major hm ?_
  rw [tapeLaw,ae_map_iff (project_meas W).aemeasurable (measurableSet_le hm.norm h.1.norm)]
  filter_upwards [hv,u.version] with z hz hu
  rwa [Function.comp_apply,hu]

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem RawMajor.ou (h : RawMajor W ρ (2*p) F a b r) (hp : p ≠ 0)
    (hs : (Channel.joint W n).Test S (J.comp k.toContinuousLinearMap.adjoint))
    (hi : MemLp S 2 ν₀) (hg : Measurable g)
    (hv : ∀ᵐ z ∂ν₀, ‖g (S z)‖ ≤ ‖F (project W z)‖) :
    Pieces W ρ (2*p) (fun z => ‖hs.ou W hi g z‖) (stop*a) (stop*b) (stop*r) := by
  obtain ⟨u⟩ := realize hs
  have hQ := h.composed u hg hv
  refine (hQ.orbit_root hp).major ?_
  letI : IsProbabilityMeasure ((ν₀).map S) := isProbabilityMeasure_map hs.measured.aemeasurable
  let d := Classical.choice (hs.have_fresh W hi)
  filter_upwards [fresh_orbit u hg hs.measured d] with z hz
  change ‖‖k (d.potential g (S z))‖‖ ≤ ‖stop * (orbit W).smooth (g ∘ u.read) (project W z)‖
  rw [Real.norm_of_nonneg (norm_nonneg _),k.norm_map]
  exact hz.trans (le_abs_self _)

local instance annulusFrozenOUSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenOUBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem RawMajor.primitive (h : RawMajor W ρ (2*p) F a b r) (hp : p ≠ 0)
    (j : Fin n → Channel) (l : RealTorusL2 →ₗᵢ[ℝ] Channel.Directions n)
    {G : Raw.Tape j → ℝ} (hg : Measurable G)
    (hv : ∀ᵐ z ∂ν₀, ‖G (Raw.localField W j l z)‖ ≤ ‖F (project W z)‖) :
    Pieces W ρ (2*p) (fun z => ‖Raw.primitive W j l G z‖) (stop*a) (stop*b) (stop*r) :=
  h.ou hp (Raw.local_test W j l) (Raw.local_square W j l) hg hv

end Pieces
end Critical.Tangent.Even
