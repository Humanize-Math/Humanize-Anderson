import Critical.LoopFlux
import Critical.LoopGreen

/-! Exact time integral of the main term in dimension four.
The remaining estimate is uniform over the entire lattice. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open PAM4D FixedMass Modes MeasureTheory
local notation "X" => Coordinates 4
local notation "I" => Grid 4
variable {Q : KineticMatrix} {k d : I} {τ L T ε ℓ : ℝ}

def traceGreen (Q : KineticMatrix) (τ : ℝ) (k : I) :=
  ∑ i : Fin 4, green Q τ k (axis i)

theorem trace_integral (hQ : matrixCube Q (1/8)) (k : I) (τ : ℝ) :
    (∫ t in (0:ℝ)..τ, traceHeat Q k t) = traceGreen Q τ k := by
  let f (i : Fin 4) := heat Q k (axis i)
  unfold traceHeat traceGreen
  rw [intervalIntegral.integral_finset_sum (f := f)
    (fun i _ => (heat_cont Q k (axis i)).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun i _ => heat_integral hQ k (axis i) τ

theorem rate_integral (k : I) (τ : ℝ) :
    (∫ t in (0:ℝ)..τ, rate k t) = flux k τ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := flux k) (fun u _ => flux_deriv k u)
    (Continuous.intervalIntegrable (by unfold rate freeHeatSymbol;fun_prop) _ _)]
  simp [flux]

theorem trace_mode (ht : 0 ≤ τ) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η) (k : I) :
    |traceGreen Q τ k - flux k τ| ≤ τ^2*(800000*(Real.sqrt τ+η)+256*τ) := by
  have hc : matrixCube Q (1/8) := fun i j => (hQ i j).trans hu
  have ha : Continuous (traceHeat Q k) := continuous_finset_sum _ (fun i _ => heat_cont Q k (axis i))
  have hb : Continuous (rate k) := by unfold rate freeHeatSymbol;fun_prop
  rw [← trace_integral hc,← rate_integral,
    ← intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  have heq : τ^2*(800000*(Real.sqrt τ+η)+256*τ) =
      (800000*τ*(Real.sqrt τ+η)+256*τ^2)*τ := by ring
  rw [heq]
  apply integrate ht
  intro t hs
  refine (trace_cost hs.1 he hu hQ k).trans ?_
  have h₀ := hs.1
  have h₁ := hs.2
  gcongr

end Critical.TwoLoop.Return.Difference
