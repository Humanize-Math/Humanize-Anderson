import Critical.FastDropSlices
import Critical.AlarmMassSparse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastDropRareSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastDropRareOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open ProbabilityTheory
namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r J E : ℝ}

open Shield.Alarm Seed
variable {ρ : ℝ} (p : Cover ρ)

variable {D₀ J₀ τ U₀ : ℝ} {Live : Fin p.n → Set Ω}

/-- The fourth moment can be much smaller than the deterministic
amplitude on a truncated sample. The threshold τ separates these costs. -/
theorem rare (i : Fin p.n) (hw : 0 < ρ) (hu : ρ ≤ 1) (hd : 0 < D₀)
    (hj : 0 ≤ J₀) (hτ : 0 < τ)
    (hm : ∀ l, MeasurableSet (Live l)) (ha : ∀ l, μ.real (Live l) ≤ J₀)
    (hf : Measurable X) (hb : ∀ z, |X z| ≤ A)
    (hX : (∫ z, (X z)^4 ∂μ) ≤ U₀)
    (hn : ∀ z, (∀ l ∈ neighborhood p i D₀, z ∉ Live l) → X z = 0) :
    (∫ z, (X z)^2 ∂μ) ≤ U₀/τ + τ*((2*D₀+1)^4*J₀) := by
  let G := {z | X z ≠ 0}.indicator (fun _ => (1:ℝ))
  have hg : Measurable G := measurable_const.indicator (hf (measurableSet_singleton 0).compl)
  have he (z : Ω) : |G z| ≤ 1 := by
    by_cases hz : X z ≠ 0
    · simp [G,hz]
    · simp [G,hz]
  have h₀ : (∫ z, (G z)^2 ∂μ) ≤ (2*D₀+1)^4*J₀ := by
    have hi := rare_charge p i hw hu hd hj Live hm ha G hg he
      (fun z hz => by simp [G,hn z hz])
    simpa only [one_pow,one_mul] using hi
  have hx : MemLp X 2 μ := MemLp.of_bound hf.aestronglyMeasurable A
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hy : MemLp (fun z => (X z)^2) 2 μ :=
    MemLp.of_bound (hf.pow_const 2).aestronglyMeasurable (A^2)
      (Eventually.of_forall fun z => by
        rw [norm_pow,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb z) _)
  have hy' : Integrable (fun z => (X z)^4) μ := by
    simpa only [← pow_mul] using hy.integrable_sq
  have hz : MemLp G 2 μ := MemLp.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact he z)
  have hv : (∫ z, (X z)^2 ∂μ) ≤ ∫ z, (X z)^4/τ + τ*(G z)^2 ∂μ := by
    refine integral_mono hx.integrable_sq
      ((hy'.div_const τ).add (hz.integrable_sq.const_mul τ)) ?_
    intro z
    by_cases h : X z = 0
    · simp [G,h]
    have h₁ : G z = 1 := by simp [G,h]
    change X z ^ 2 ≤ X z ^ 4 / τ + τ * G z ^ 2
    rw [h₁,one_pow,← sub_le_iff_le_add,le_div_iff₀ hτ]
    nlinarith only [sq_nonneg ((X z)^2-τ),sq_nonneg τ,sq_nonneg ((X z)^2)]
  rw [integral_add (hy'.div_const τ) (hz.integrable_sq.const_mul τ),
    integral_div,integral_const_mul] at hv
  exact hv.trans (add_le_add (div_le_div_of_nonneg_right hX hτ.le)
    (mul_le_mul_of_nonneg_left h₀ hτ.le))

end Drop
end Critical.LinearFlow.Meter

