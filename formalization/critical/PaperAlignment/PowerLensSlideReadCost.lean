import PaperAlignment.PowerLensSlideReadBall
import Critical.AlarmMassPacking
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Decay Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace
local instance lensSlideReadCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensSlideReadCostProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {x : UnitTorus} {R r E C γ : ℝ} {f : UnitTorusL2}

theorem beam_integral_price (hr : 0 < r) (hc : 0 ≤ C) (hγ : 0 < γ)
    (h : ∀ R : ℝ, 0 ≤ R → Close f x (R*r) (C*Real.exp (-(γ*R)))) :
    (∫ y, ‖f y‖) ≤ r^2*C*Mass.packing γ := by
  have hp (n : ℕ) :
      (∫ y in testing (n*r) x, ‖f y‖) ≤
        r^2*C*∑ i ∈ Finset.range n, Mass.shell γ i := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),
        Finset.range_zero,Finset.sum_empty] using (beam_integral_ball f x (le_refl 0))
    | succ n ih =>
      have hn : (n:ℝ)*r ≤ ((n:ℝ)+1)*r := by linarith
      rw [Nat.cast_succ,Finset.sum_range_succ,mul_add]
      refine (beam_integral_step (h n (by positivity)) (by positivity) hn).trans (add_le_add ih ?_)
      have ht : (2*((n:ℝ)+1))^2 ≤ (2*((n:ℝ)+1)+1)^4 := by
        refine (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) 2).trans ?_
        exact pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by norm_num)
      rw [Mass.shell,neg_mul]
      refine le_trans (b:= r^2*C*(Real.exp (-(γ*n))*(2*((n:ℝ)+1))^2)) (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) (by positivity))
      ring
  obtain ⟨R,hR⟩ := (isCompact_univ (X:=UnitTorus)).isBounded.subset_closedBall x
  obtain ⟨n,hn⟩ := exists_nat_gt (R/r)
  have he : testing (n*r) x = univ := eq_univ_of_univ_subset
    (hR.trans (Metric.closedBall_subset_closedBall ((div_lt_iff₀ hr).mp hn).le))
  have hi := hp n
  rw [he,setIntegral_univ] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Mass.shell_summable hγ).sum_le_tsum _ (fun n _ => by unfold Mass.shell; positivity)

end Critical.Shield.Alarm
end

