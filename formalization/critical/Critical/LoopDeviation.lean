import Critical.LoopWeighted

/-! The leading trace and the bounds on the other probes prior
to specializing the physical range of ℓ. -/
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
variable (m : UnitTorusMollifier) {C N δ : ℝ}

theorem scale_green (hL : 0 < L) (T C r : ℝ) :
    (L⁻¹^2*T)^2*r*(L^4*C) = C*T^2*r := by
  field_simp
  ring

theorem read_all (hL : 0 < L) (ht : 0 < T) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance m L⁻¹)) (hc : (∑' k, covariance m L⁻¹ k) ≤ L^4*C)
    (hd : squareSum (periodicFrequency 1 d) ≤ 128) :
    |read m L⁻¹ (L⁻¹^2*T) Q d| ≤ 1024*C*T^2 := by
  refine (read_bound m (by positivity) hQ hf hc hd).2.trans_eq ?_
  rw [mul_comm (1024:ℝ),scale_green hL]
  ring

def error (C T τ η : ℝ) :=
  C*T^2*(800000*(Real.sqrt τ+η)+256*τ)

theorem read_delta (hL : 0 < L) (ht : 0 < T)
    (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (hf : Summable (covariance m L⁻¹)) (hc : (∑' k, covariance m L⁻¹ k) ≤ L^4*C) :
    |(∑ i : Fin 4, read m L⁻¹ (L⁻¹^2*T) Q (axis i)) - T*torusWeight (pair m) L T| ≤
      error C T (L⁻¹^2*T) η := by
  have hh : matrixCube Q (1/8) := fun i j => (hQ i j).trans hu
  let τ := L⁻¹^2*T
  have hp : 0 ≤ τ := by unfold τ;positivity
  have hs := (read_trace m hp hh hf).sub (flux_series m hL ht)
  let f (k : I) := traceGreen Q τ k - flux k τ
  have hz : (∑' k, f k * covariance m L⁻¹ k) =
      (∑ i : Fin 4, read m L⁻¹ τ Q (axis i)) - T*torusWeight (pair m) L T :=
    (hs.congr_fun (fun k => sub_mul (traceGreen Q τ k) (flux k τ) _)).tsum_eq
  rw [← hz]
  exact (weighted (f := f) hf (covariance_nn m L⁻¹) hc
    (trace_mode hp he hu hQ)).2.trans_eq (scale_green hL _ _ _)

end Critical.TwoLoop.Return.Difference
