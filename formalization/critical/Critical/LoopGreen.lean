import Critical.LoopWave

/-! Time integration keeps both differences. A single bound on
the full interval gives a summable, scale-dependent majorant. -/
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

def green (Q : KineticMatrix) (τ : ℝ) (k d : I) :=
  2*cutoffGreenSymbol τ (matrixSymbol Q k) - cutoffGreenSymbol τ (matrixSymbol Q (k+d)) -
    cutoffGreenSymbol τ (matrixSymbol Q (k-d))

theorem heat_cont (Q : KineticMatrix) (k d : I) : Continuous (heat Q k d) := by
  unfold heat freeHeatSymbol
  fun_prop

theorem heat_integral (hQ : matrixCube Q (1/8)) (k d : I) (τ : ℝ) :
    (∫ t in (0:ℝ)..τ, heat Q k d t) = green Q τ k d := by
  have hp (j : I) : 0 < matrixSymbol Q j := (matrixHeat Q hQ).pos j
  have hc (j : I) : IntervalIntegrable (fun t => freeHeatSymbol t (matrixSymbol Q j)) volume 0 τ :=
    Continuous.intervalIntegrable (by unfold freeHeatSymbol;fun_prop) _ _
  unfold heat green
  rw [intervalIntegral.integral_sub (((hc k).const_mul 2).sub (hc (k+d))) (hc (k-d)),
    intervalIntegral.integral_sub ((hc k).const_mul 2) (hc (k+d)),
    intervalIntegral.integral_const_mul,heat_time (hp k),heat_time (hp (k+d)),heat_time (hp (k-d))]

theorem integrate {f : ℝ → ℝ} (ht : 0 ≤ τ) (h : ∀ t ∈ Icc 0 τ, |f t| ≤ M) :
    |∫ t in (0:ℝ)..τ, f t| ≤ M*τ := by
  rw [← Real.norm_eq_abs]
  have hh : ‖∫ t in (0:ℝ)..τ, f t‖ ≤ M*|τ-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht]
    exact fun t hs => (Real.norm_eq_abs _).trans_le (h t ⟨hs.1.le,hs.2⟩)
  rwa [sub_zero,abs_of_nonneg ht] at hh

theorem green_bound (ht : 0 ≤ τ) (hQ : matrixCube Q (1/8)) (k : I)
    (hd : squareSum (periodicFrequency 1 d) ≤ 128) :
    |green Q τ k d| ≤ 1024*τ^2 := by
  rw [← heat_integral hQ,sq,← mul_assoc]
  exact integrate ht fun t hs => (heat_estimate hs.1 (by norm_num) le_rfl hQ k hd).2.trans
    (mul_le_mul_of_nonneg_left hs.2 (by norm_num))

end Critical.TwoLoop.Return.Difference
