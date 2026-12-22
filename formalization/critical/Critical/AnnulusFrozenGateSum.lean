import Critical.AnnulusFrozenCoefficients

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
local instance annulusFrozenGateSumInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenGateSumSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenGateSumBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K δ ε : ℝ} {F : Tape → ℝ}

open Channel
private theorem measured_entry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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



theorem gated_cells (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (hs : s ⊆ d.active)
    (w : Γ → I × I → ℝ) (hw : ∀ i, Measurable (fun t => w t i))
    (ν : Measure Γ) [IsProbabilityMeasure ν] (hk : 2 ≤ K) (he : 0 < ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hc : ∀ t, totalWeight d s (w t) ≤ c)
    (hv : ∀ t, ∀ i ∈ s, w t i ≠ 0 → Cell W (v.readings W j) d i.1 t ρ a b r) :
    let m := (v.readings W j).motion W (d.stencil n)
    Allowance W ρ 128 (fun z => ∫ t, ∑ i ∈ s, w t i * ‖m.term t i z‖ ∂ν)
      (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K r) ε := by
  intro m
  rw [← zero_add ε]
  refine Allowance.offsets (F := fun t z => ∑ i ∈ s, w t i * ‖m.term t i z‖)
    ν (by decide) ?_ he (fun t => ?_)
  · exact Finset.measurable_sum s (f:=fun i (p : Γ × (ℕ → Ω)) => w p.1 i * ‖m.term p.1 i p.2‖)
      (fun i _ => by
        refine ((hw i).comp measurable_fst).mul ?_
        have h := (measured_entry W (v.readings W j) (d.stencil n) i).norm.measurable.comp measurable_swap
        simpa only [Function.comp_def,Prod.swap] using h)
  obtain ⟨Z,hZ,hz⟩ := coefficients_of_cell j v d s hs (w t) t hk (hv t)
  have hk' : 0 ≤ K := by linarith
  have hn := stop_pos
  have hg := primitiveCap_nn A
  have hl := standard_bound.pos
  have hip (x : ℝ) (hx : 0 ≤ x) : 0 ≤ pairFee K x := by
    exact mul_nonneg (by norm_num) (le_max_of_le_left (by positivity))
  have h₁ : 0 ≤ pairLoss A K r := by unfold pairLoss; positivity
  refine Allowance.of_raw (hZ.expand (hip a ha) (hip b hb) h₁ (hc t)) ?_
  filter_upwards [hz] with z h
  exact h.trans ((le_abs_self _).trans (Real.norm_eq_abs _).ge)


theorem gated_average (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (hs : s ⊆ d.active)
    (w : Γ → I × I → ℝ) (hw : ∀ i, Measurable (fun t => w t i))
    (ν : Measure Γ) [IsProbabilityMeasure ν] (hk : 2 ≤ K) (he : 0 < ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r+δ) (hc : ∀ t, totalWeight d s (w t) ≤ c)
    (hv : ∀ t, ∀ i ∈ s, w t i ≠ 0 → Allowance W ρ 128 (v.G i.1 t) a b r δ) :
    let m := (v.readings W j).motion W (d.stencil n)
    Allowance W ρ 128 (fun z => ∫ t, ∑ i ∈ s, w t i * ‖m.term t i z‖ ∂ν)
      (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K (r+δ)) ε := by
  intro m
  exact gated_cells j v d s hs w hw ν hk he ha hb hr hc (fun t i hi hw =>
    recurrent_cell j v d i.1 t (hv t i hi hw))

end Pieces
end Critical.Tangent.Even
