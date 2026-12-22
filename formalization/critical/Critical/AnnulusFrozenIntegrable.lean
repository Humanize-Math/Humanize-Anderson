import Critical.AnnulusFrozenGateSum
import Critical.AnnulusAtlasMoments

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
local instance annulusFrozenIntegrableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenIntegrableSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenIntegrableBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K δ ε : ℝ} {F : Tape → ℝ}

open Channel
theorem measured_term (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {j : Fin n → Channel} (v : Raw.Readings j Γ I A) (d : Stencil Γ I n A)
    (p : I × I) :
    StronglyMeasurable (fun z : (ℕ → Ω) × Γ => (v.motion W d).term z.2 p z.1) := by
  have h₁ := (((v.realize W d).tested p.1).comp measurable_swap).stronglyMeasurable
  have h₂ : StronglyMeasurable (fun z : (ℕ → Ω) × Γ => d.h p.2 z.2) :=
    (d.measured p.2).comp_measurable measurable_snd
  have h₃ := ((scalarSample_measurable W (d.measured p.2)).comp measurable_swap).stronglyMeasurable
  have h₄ := ((v.realize W d).moved p.1).comp_measurable measurable_swap
  have hc : StronglyMeasurable (fun _ : (ℕ → Ω) × Γ => -d.weight p.1 p.2/d.denom p.1) :=
    stronglyMeasurable_const
  exact hc.smul ((h₁.smul h₂).sub (h₃.smul h₄))




local notation "M" => (Real.exp (10*A) + Real.exp (10*A))

theorem term_lp (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {j : Fin n → Channel} (v : Raw.Readings j Γ I A) (d : Stencil Γ I n A)
    {ν : Measure Γ} [IsProbabilityMeasure ν] (p : I × I) (hp : p ∈ d.active) (k : ℕ) :
    MemLp (fun q : (ℕ → Ω) × Γ => (v.motion W d).term q.2 p q.1) k ((ν₀).prod ν) := by
  let b := v.motion W d
  let G (q : (ℕ → Ω) × Γ) :=
    ‖-d.weight p.1 p.2/d.denom p.1‖ * (M + Turn.stop * M * ‖b.noise q.2 p.2 q.1‖)
  have he : MemLp G k ((ν₀).prod ν) := by
    have hg := scalarSample_moment W (ρ:=ν) (d.measured p.2) (fun t => d.unit t _ hp) k
    exact ((memLp_const M).add (hg.norm.const_mul (Turn.stop*M))).const_mul _
  refine he.mono' (measured_term W v d p).aestronglyMeasurable ?_
  filter_upwards [v.pair_bound W d (ρ:=ν) p hp] with q hq
  change ‖(-d.weight p.1 p.2/d.denom p.1) • (b.localY q.2 p.1 q.1 • d.h p.2 q.2 -
    b.noise q.2 p.2 q.1 • b.primitive q.2 p.1 q.1)‖ ≤
      ‖-d.weight p.1 p.2/d.denom p.1‖ * (M + Turn.stop * M * ‖b.noise q.2 p.2 q.1‖)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,d.unit q.2 p hp,mul_one,Real.norm_eq_abs,mul_comm (Turn.stop*M)]
  exact add_le_add hq.1 (mul_le_mul_of_nonneg_left hq.2 (norm_nonneg _))


end Pieces
end Critical.Tangent.Even

