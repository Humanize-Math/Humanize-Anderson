import Critical.AnnulusBallRadius
import Critical.ContactClusterFar
import Critical.TangentFlowSpaceFormalSlots


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceRegionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceRegionProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The two vectors can use all raw white noises in their respective regions. -/
theorem regions (hr : 0 < R) (L : Finset ι)
    (hgap : ∀ a ∈ L, ∀ b ∉ L, 8*R ≤ dist (x a) (x b))
    {Y : ι → (ℕ → Ω) → ℂ}
    (hy : ∀ i, Measurable[(rawInfo W (Metric.closedBall (x i) R)).space] (Y i)) :
    IndepFun (fun ω (i : L) ↦ Y i.1 ω) (fun ω (i : {i // i ∉ L}) ↦ Y i.1 ω) ν₀ := by
  let U := ⋃ i : L, Metric.closedBall (x i) R
  let V := ⋃ i : {i // i ∉ L}, Metric.closedBall (x i) R
  have hd : Disjoint U V := by
    refine Set.disjoint_left.mpr ?_
    intro z hu hv
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hv
    have hu' := Metric.mem_closedBall.mp hi
    have hv' := Metric.mem_closedBall.mp hk
    have hc := (dist_triangle_left (x i) (x k) z)
    linarith only [hr,hu',hv',hc,hgap i i.property k k.property,
      dist_comm (x i) z,dist_comm (x k) z]
  have hl : Measurable[(rawInfo W U).space] (fun ω (i : L) ↦ Y i.1 ω) := by
    letI : MeasurableSpace (ℕ → Ω) := (rawInfo W U).space
    exact measurable_pi_lambda _ fun i => (hy i).mono
      (rawInfo_mono (Set.subset_iUnion (fun j : L => Metric.closedBall (x j) R) i)) le_rfl
  have ht : Measurable[(rawInfo W V).space] (fun ω (i : {i // i ∉ L}) ↦ Y i.1 ω) := by
    letI : MeasurableSpace (ℕ → Ω) := (rawInfo W V).space
    exact measurable_pi_lambda _ fun i => (hy i).mono
      (rawInfo_mono (Set.subset_iUnion
        (fun j : {i // i ∉ L} => Metric.closedBall (x j) R) i)) le_rfl
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (rawRead_indep W hd) hl.comap_le) ht.comap_le

/-- A single normalised random entry. The local approximants need no common
    exceptional set as the cumulant comparison takes place in L⁴. -/
structure Wire (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : (ℕ → Ω) → ℂ) (p : Ends) (δ : ℝ) (ε : ℝ → ℝ) : Prop where
  meas : Measurable X
  bound : eLpNorm X 4 ν₀ ≤ 1
  long : ∀ R ≥ δ, 2*R ≤ dist p.1 p.2 → eLpNorm X 4 ν₀ ≤ ENNReal.ofReal (ε R)
  keep : ∀ R ≥ δ, ∃ Y : (ℕ → Ω) → ℂ,
    Measurable[(rawInfo W (Metric.closedBall p.1 R)).space] Y ∧
    (∀ n : ℕ, MemLp Y n ν₀) ∧ eLpNorm Y 4 ν₀ ≤ 1 ∧
    eLpNorm (X-Y) 4 ν₀ ≤ ENNReal.ofReal (ε R)

end Warm

end Critical.Tangent.Cubic
