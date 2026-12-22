import Critical.LoopAxis

/-! The four diagonal curvatures combine to a heat-time
derivative plus the contribution from the reference mass. -/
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

def flux (k : I) (t : ℝ) :=
  4*unit*t^2*freeHeatSymbol t (massiveFrequency 1 k)

def rate (k : I) (t : ℝ) :=
  unit*(8*t-4*t^2*massiveFrequency 1 k)*freeHeatSymbol t (massiveFrequency 1 k)

theorem flux_deriv (k : I) (t : ℝ) : HasDerivAt (flux k) (rate k t) t := by
  convert (((hasDerivAt_id' t).pow 2).const_mul (4*unit)).mul
    (((hasDerivAt_id' t).neg.mul_const (massiveFrequency 1 k)).exp) using 1
  unfold rate freeHeatSymbol
  ring

theorem mass_cost (ht : 0 ≤ t) (k : I) :
    |(∑ i : Fin 4, main k (axis i) t) - rate k t| ≤ 256*t^2 := by
  have he : (∑ i : Fin 4, main k (axis i) t) - rate k t = flux k t := by
    rw [diagonal_main,rate,flux]
    unfold massiveFrequency
    ring
  have hu : freeHeatSymbol t (massiveFrequency 1 k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (massiveFrequency_pos zero_lt_one k).le)
  have hl := zero_le_one.trans unit_range.1
  rw [he,flux,abs_mul,abs_of_pos (freeHeatSymbol_pos _ _),abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hu).trans
    (mul_le_mul_of_nonneg_right (by linarith only [unit_range.2]) (sq_nonneg _))

def traceHeat (Q : KineticMatrix) (k : I) (t : ℝ) :=
  ∑ i : Fin 4, heat Q k (axis i) t

theorem trace_cost (ht : 0 ≤ t) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η) (k : I) :
    |traceHeat Q k t - rate k t| ≤ 800000*t*(Real.sqrt t+η)+256*t^2 := by
  refine (abs_sub_le _ (∑ i : Fin 4, main k (axis i) t) _).trans
    (add_le_add ?_ (mass_cost ht k))
  unfold traceHeat
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ =>
    (heat_estimate (d := axis i) ht he hu hQ k ?_).1)).trans_eq ?_)
  · rw [freq_sq]
    linarith only [unit_range.2]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Critical.TwoLoop.Return.Difference
