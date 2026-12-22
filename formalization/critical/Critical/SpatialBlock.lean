import Critical.SpatialExterior

/-! The local block estimate on every trajectory with no late nearby insertions.
The constants are independent of the test width and the initial microscopic cutoff. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {k : ℕ} {Y : ℕ → Contact (Space Ω) β}

def blockCost (q : Plan β) (K d C : ℝ) :=
  blockFee q K * (probeCost d C * netCost)^2 + 1

theorem blockCost_nn (q : Plan β) (K d C : ℝ) : 0 ≤ blockCost q K d C :=
  add_nonneg (mul_nonneg (blockFee_nn q K) (sq_nonneg _)) zero_le_one

theorem Chain.block (h : Chain a z k w κ K Y) (ha : a.Origin W₀ φ L B)
    (hc : Clear a z k) (hs : Smooth w d C) (hd : 0 < d)
    (ht : outsideFee β C * Real.exp (-(d*a.N^3))*Real.exp (2*a.N) ≤ a.N^(-2:ℝ))
    (p : Record.Box) :
    Nonempty (Block (probe h.ladder.positive a.N p)
      (ShortLift.R w ((Y (a.r.k-k)).G z)) (ShortLift.R w ((Y 0).G z)) a.N (blockCost q K d C)) := by
  obtain ⟨f⟩ := cover h.ladder.positive
  let E (i : Fin f.n) := box a.N w ∩ f.label ⁻¹' {i}
  have he (i) : MeasurableSet (E i) :=
    measurableSet_closedBall.inter (f.meas (measurableSet_singleton i))
  have hb (i) : E i ⊆ box a.N w := Set.inter_subset_left
  have hh (i) : E i ⊆ Metric.closedBall (f.center i) w := by
    rintro u ⟨_,hu⟩
    change f.label u = i at hu
    subst i
    exact f.near u
  have hu : (⋃ i, E i) = box a.N w :=
    Set.Subset.antisymm (Set.iUnion_subset hb)
      (fun x hx => Set.mem_iUnion.mpr ⟨f.label x,hx,rfl⟩)
  obtain ⟨levels⟩ := h.levels ha hc E he hb (fun i => ⟨_,hh i⟩)
  refine ⟨{
    n := f.n
    cell := E
    meas := he
    disjoint := ?_
    D := blockFee q K
    L := probeCost d C * netCost
    E := 1
    nonneg := blockFee_nn q K
    levels := levels
    mass := ?_
    outside := ?_
    budget := le_rfl }⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    exact hij ((show f.label x = i from h₁.2).symm.trans h₂.2)
  · refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      cell_probe hs h.test_small hd p a.N (he i) (hh i))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (polynomial_sum f h.ladder.positive h.test_small.unit 0)
      (probeCost_nn d hs.nn)
  · have eq : cellProject (⋃ i, E i) (MeasurableSet.iUnion he) =
        cellProject (box a.N w) measurableSet_closedBall := by congr 1
    simp only [eq]
    exact h.outside hs hd ht p

theorem chain_blocks (q : Plan β) {m : Method q.setup} (K : ℝ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ N : ℝ in atTop, ∀ {a : Course (Space Ω) m}
      {z : Space Ω} {k : ℕ} {w κ : ℝ} {Y : ℕ → Contact (Space Ω) β},
      a.N = N → a.Origin W₀ φ L B → Clear a z k → ∀ h : Chain a z k w κ K Y, ∀ p : Record.Box,
      Nonempty (Block (probe h.ladder.positive a.N p)
        (ShortLift.R w ((Y (a.r.k-k)).G z)) (ShortLift.R w ((Y 0).G z)) a.N K₀) := by
  obtain ⟨C,d,hC,hd,hs⟩ := smooth
  refine ⟨blockCost q K d C,blockCost_nn q K d C,?_⟩
  filter_upwards [tail_discard hd (outsideFee_nn q.beta hC)] with N hN
  intro a z k w κ Y hn ha hc h p
  subst N
  have hw := h.test_small
  exact h.block ha hc (hs hw.pos hw.unit hw.pi hd le_rfl) hd hN.2 p

end Critical.Shield.Spatial
