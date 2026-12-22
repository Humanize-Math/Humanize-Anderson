import Critical.TransitPadOU

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance transitPadAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Channel Local
open Metric

namespace Pad

local instance TransitPadAverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance TransitPadAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {m : ℕ} (h : m ≤ n)

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {Γ I : Type} [MeasurableSpace Γ] {A : ℝ}
  {a : Fin (n+1) → Channel}
local notation "up₀" => (Nat.succ_le_succ h)

variable (d : Raw.Readings (short (next h) a) Γ I A) (g : GridPairs Γ I A)
local notation "d₁" => (increase h (a:=a) d)
local notation "lg₀" => (g.stencil n)
local notation "sm₀" => (g.stencil m)

theorem term (t : Γ) (p : I × I) :
    ∀ᵐ z ∂ν₀, down up₀ (((d₁).motion W lg₀).term t p z) = (d.motion W sm₀).term t p z := by
  have ht : down up₀ (((d₁).motion W lg₀).h t p.2) = (d.motion W sm₀).h t p.2 := by
    change down up₀ (Local.test n (g.center p.2 t) (g.cell p.2)) = Local.test m (g.center p.2 t) (g.cell p.2)
    rw [←up_test h]
    apply PiLp.ext
    intro i
    exact up_early _ _ _
  have hn : ((d₁).motion W lg₀).noise t p.2 =ᵐ[ν₀] (d.motion W sm₀).noise t p.2 := by
    have hu := sample W up₀ (Local.test m (g.center p.2 t) (g.cell p.2))
    rw [up_test h] at hu
    exact hu
  filter_upwards [localY W h (a:=a) d g p.1 t,hn,primitive W h (a:=a) d g p.1 t] with z h₁ h₂ h₃
  simp only [Motion.term,map_smul,map_sub,ht,h₁,h₂,h₃]
  rfl

theorem raw (t : Γ) :
    ∀ᵐ z ∂ν₀, down up₀ (((d₁).motion W lg₀).raw t z) = (d.motion W sm₀).raw t z := by
  have ht : ∀ᵐ z ∂ν₀, ∀ p ∈ g.active,
      down up₀ (((d₁).motion W lg₀).term t p z) = (d.motion W sm₀).term t p z :=
    (ae_ball_iff g.active.countable_toSet).mpr (fun p _ => term W h (a:=a) d g t p)
  filter_upwards [ht] with z hz
  rw [Motion.raw,map_sum,Motion.raw]
  exact Finset.sum_congr rfl hz

theorem average (ρ : Measure Γ) [IsProbabilityMeasure ρ] (hA : 1 ≤ A) :
    ∀ᵐ z ∂ν₀, down up₀ (((d₁).motion W lg₀).average ρ z) = (d.motion W sm₀).average ρ z := by
  letI : MeasurableSpace (Directions (m+1)) := borel _
  letI : BorelSpace (Directions (m+1)) := ⟨rfl⟩
  have ht : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂ρ,
      down up₀ (((d₁).motion W lg₀).raw t z) = (d.motion W sm₀).raw t z :=
    (Measure.ae_ae_comm (p := fun z t =>
      down up₀ (((d₁).motion W lg₀).raw t z) = (d.motion W sm₀).raw t z)
      (measurableSet_eq_fun
        ((down up₀).continuous.comp_stronglyMeasurable ((d₁).measured_raw W lg₀)).measurable
        (d.measured_raw W sm₀).measurable)).mpr (Eventually.of_forall (raw W h (a:=a) d g))
  obtain ⟨c,_⟩ := (d₁).pack W lg₀ (ρ:=ρ) hA
  filter_upwards [ht,(c.aggregate.integrable (by norm_num)).prod_right_ae] with z hz hi
  rw [Motion.average,← (down up₀).integral_comp_comm hi,Motion.average]
  exact integral_congr_ae hz


end Pad
end Critical.Tangent.Cylindrical
