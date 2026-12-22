import Critical.AnnulusFrozenAccept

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
local instance annulusFrozenRawAverageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenRawAverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenRawAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K δ ε : ℝ} {F : Tape → ℝ}

theorem recurrent_scan (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (hs : s ⊆ d.active)
    (t : Γ) (hk : 2 ≤ K)
    (hv : ∀ i ∈ s, Allowance W ρ 128 (v.G i.1 t) a b r δ) :
    let m := (v.readings W j).motion W (d.stencil n)
    let c := weightSum d s
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K (r+δ)) ∧
      ∀ᵐ z ∂ν₀, ‖∑ i ∈ s, m.term t i z‖ ≤ Z (project W z) := by
  intro m c

  apply partial_motion (v.readings W j) d s hs t hk
  intro i hi
  have hm : Measurable (v.G i.1 t) := (v.measured i.1).comp (measurable_const.prodMk measurable_id)
  exact (hv i hi).visible j (Raw.Scan.rebuild W j) hm (v.bound i.1 t)


open Channel
private theorem measured_partial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {j : Fin n → Channel} (v : Raw.Readings j Γ I A) (d : Stencil Γ I n A)
    (s : Finset (I × I)) :
    StronglyMeasurable (fun z : (ℕ → Ω) × Γ => ∑ i ∈ s, (v.motion W d).term z.2 i z.1) := by
  refine Finset.stronglyMeasurable_sum (f:=fun p (z : (ℕ → Ω) × Γ) =>
    (v.motion W d).term z.2 p z.1) s fun p _ => ?_
  have h₁ := (((v.realize W d).tested p.1).comp measurable_swap).stronglyMeasurable
  have h₂ : StronglyMeasurable (fun z : (ℕ → Ω) × Γ => d.h p.2 z.2) :=
    (d.measured p.2).comp_measurable measurable_snd
  have h₃ := ((scalarSample_measurable W (d.measured p.2)).comp measurable_swap).stronglyMeasurable
  have h₄ := ((v.realize W d).moved p.1).comp_measurable measurable_swap
  have hc : StronglyMeasurable (fun _ : (ℕ → Ω) × Γ => -d.weight p.1 p.2/d.denom p.1) :=
    stronglyMeasurable_const
  exact hc.smul ((h₁.smul h₂).sub (h₃.smul h₄))


theorem offset_motion (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (hs : s ⊆ d.active)
    (ν : Measure Γ) [IsProbabilityMeasure ν] (hk : 2 ≤ K) (he : 0 < ε)
    (hv : ∀ t, ∀ i ∈ s, Allowance W ρ 128 (v.G i.1 t) a b r δ) :
    let m := (v.readings W j).motion W (d.stencil n)
    let c := weightSum d s
    Allowance W ρ 128 (fun z => ∫ t, ‖∑ i ∈ s, m.term t i z‖ ∂ν)
      (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K (r+δ)) ε := by
  intro m c
  have hm := ((measured_partial W (v.readings W j) (d.stencil n) s).norm.measurable).comp
    measurable_swap
  rw [← zero_add ε]
  refine Allowance.offsets (F := fun t z => ‖∑ i ∈ s, m.term t i z‖)
    ν (by decide) hm he (fun t => ?_)
  obtain ⟨Z,hZ,hz⟩ := recurrent_scan j v d s hs t hk (hv t)
  refine Allowance.of_raw hZ ?_
  filter_upwards [hz] with z h
  rw [norm_norm]
  exact h.trans ((le_abs_self _).trans (Real.norm_eq_abs _).ge)

end Pieces
end Critical.Tangent.Even
