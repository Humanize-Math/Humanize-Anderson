import Critical.OuterActual
import Critical.OuterMembership
import Critical.OuterMultiply
import Critical.OuterChart
import Critical.OuterComm

/-! No boundary moment assumptions. The cutoff threshold and both
constants are uniform over all matrices in the prescribed cube and
all representatives of the fixed test. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology Setup
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def threshold := counterCost (((2 * φ.radius)^2 * φ.bound)^2)

theorem threshold_nonneg : 0 ≤ threshold φ := by
  have := sumCost_nonneg
  unfold threshold counterCost
  positivity

theorem uniform_cost : ∀ f : UnitTorusL2, RealProbe f → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ N in atTop, ∀ i, Record.Corridor N i →
      ∀ G (hG : matrixCube G (1/8)) (b : Probe f),
        (physical φ W i G hG).Estimates b (P : Measure Ω) (threshold φ) K := by
  intro f hf
  obtain ⟨C,hC,hp⟩ := probe_cost.{v} hf
  let m := ((2 * φ.radius)^2 * φ.bound)^2
  have hm : 0 ≤ m := sq_nonneg _
  let n := noiseCost φ
  have hn : 0 ≤ n := by unfold n noiseCost; positivity
  let A := both (sourceCost m n)
  have hA : 0 ≤ A := both_nonneg (sourceCost_nonneg hm hn)
  refine ⟨budget A (n*A) C (counterCost m),budget_pos hA (mul_nonneg hn hA),?_⟩
  filter_upwards [small.{v},
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2 * φ.radius))]
    with N hs hball
  intro i hi G hG b
  let d := physical φ W i G hG
  have he : Real.exp N = 1 / i.ε := by
    rw [← hi.length]
    exact Real.exp_log (one_div_pos.mpr i.positive)
  rw [he,lt_div_iff₀ i.positive] at hball
  have hcell : i.ε * φ.radius < 1 / 2 := by linarith
  obtain ⟨h₁,h₂,h₃⟩ := hp b d
  exact actual_estimates φ W i G hG (b := b) (C := C) (hs d hi) ⟨hC,h₁,h₂,h₃⟩ hm hn
    (noise_second φ W i hcell)
    (fun _ h => (v_chaos φ W i G hG).multiply (a := d) (φ := φ) rfl hcell h)
    (fun _ h => (w_chaos φ W i G hG (d.contraction (P : Measure Ω))).multiply
      (a := d) (φ := φ) rfl hcell h)

theorem outer_bounds : Chart.OuterBounds φ W (threshold φ) :=
  uniform_cost φ W

end Critical.Trajectory.FirstContact.Outer
