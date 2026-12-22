import Critical.FastDropSpread

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastDropCostsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastDropCostsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open ProbabilityTheory
namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r J E : ℝ}

open Shield.Alarm Seed
variable {ρ : ℝ} (p : Cover ρ)

open Shield.Method.Vary

structure Charges (p : Cover ρ) (μ : Measure Ω) (b f : ℝ → Modes.Sample Ω)
    (r s t : ℝ) (a L : Coordinates.Kinetic) (P Q : Ω → Op) (σ A B : ℝ)
    (live : ℝ → Fin p.n → Set Ω) where
  d : GridDrop.Budget ρ
  four : d.D = 4
  amount : d.cost ≤ B^2
  large : 0 < A
  small : 0 < B
  initial : variance (ordinary (b r) t a 0) μ ≤ A^2
  initialMark : variance (observed (b r) t a L (changeScreen (b r) s t a P) σ) μ ≤ A^2
  alarm : ∀ᶠ u in 𝓝 r, ∀ i, μ.real (live u i) ≤ d.J/2
  base : Remote d p μ (tile p b f r t a)
  moving : ∀ᶠ u in 𝓝[≠] r,
    Remote d p μ (tileSecant p b f r t a L (changeScreen (b r) s t a P) Q σ u)

variable {p} {live : ℝ → Fin p.n → Set Ω}

theorem Charges.localized (h : Charges p μ b f r s t a L P Q σ A B live)
    (hm : ∀ u i, MeasurableSet (live u i))
    (hf : ∀ᶠ u in 𝓝 r, ∀ i z, (∀ l ∈ neighborhood p i 4, z ∉ live u l) →
      Clear p b f i z u) :
    Localized μ b f r s t a L P Q σ A B := by
  have ha := h.alarm.self_of_nhds
  have h₀ := hf.self_of_nhds
  refine ⟨h.large,h.small,h.initial,h.initialMark,⟨_,h.base.scatter (hm r)
    (fun i => (ha i).trans (half_le_self h.d.rare)) ?_ (pair_sum p h.d.lower) h.amount⟩,
    ρ^2*(p.n*h.d.K),?_⟩
  · rw [h.four]
    exact fun i z hz => tile_off p (h₀ i z hz)
  filter_upwards [h.moving,(h.alarm.and hf).filter_mono nhdsWithin_le_nhds] with u hu he
  let G (i : Fin p.n) := live r i ∪ live u i
  have hg (i) : MeasurableSet (G i) := (hm r i).union (hm u i)
  have hc (i) : μ.real (G i) ≤ h.d.J := by
    refine (measureReal_union_le _ _).trans ?_
    exact (add_le_add (ha i) (he.1 i)).trans_eq (add_halves _)
  refine hu.scatter hg hc ?_ (secant_sum p h.d.lower u) h.amount
  rw [h.four]
  intro i z hz
  exact secant_off p (h₀ i z fun l hl h' => hz l hl (Or.inl h'))
    (he.2 i z fun l hl h' => hz l hl (Or.inr h'))

end Drop
end Critical.LinearFlow.Meter

