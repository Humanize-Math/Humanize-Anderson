import Critical.LoopOscillation

/-! A Fourier second difference of the heat symbol is multiplication
by a cosine increment in physical space. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
def shift (m : UnitTorusMollifier) (L : ℝ) (d k : I) :=
  2*change m L⁻¹ k - change m L⁻¹ (k+d) - change m L⁻¹ (k-d)

theorem shift_sum (hL : 0 < L) (ht : 0 < t) (d : I) :
    HasSum (fun k : I => multiplier L t k * shift m L d k)
      (∫ x, increment m L d x * periodHeat4Real L t x) := by
  let F (k : I) (x : X) := multiplier L t k * (increment m L d x * tone L k x)
  have hc (k : I) : Integrable (fun x => increment m L d x * tone L k x) := by
    refine (increment_int m L d).mono ((increment_cont m _ _).mul
      (tone_cont _ _)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_eq_abs (tone _ _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hi (k : I) : Integrable (F k) := (hc k).const_mul _
  have hn : Summable (fun k => ∫ x, ‖F k x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((multiplier_sum hL ht).mul_right (∫ x, ‖increment m L d x‖))
    intro k
    rw [← integral_const_mul]
    refine integral_mono (hi k).norm ((increment_int _ _ _).norm.const_mul _) ?_
    intro x
    simp only [F,norm_mul,Real.norm_eq_abs (multiplier _ _ _),
      abs_of_pos (multiplier_pos hL t k),Real.norm_eq_abs (tone _ _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
      (Real.abs_cos_le_one _)) (multiplier_pos hL t k).le
  have hh (x : X) : (∑' k, F k x) = increment m L d x * periodHeat4Real L t x := by
    apply HasSum.tsum_eq
    refine ((tone_heat hL ht x).mul_left (increment m L d x)).congr_fun fun k => ?_
    exact mul_left_comm _ _ _
  have hs := hasSum_integral_of_summable_integral_norm hi hn
  simp_rw [hh] at hs
  refine hs.congr_fun fun k => ?_
  unfold F shift
  rw [integral_const_mul,increment_mode]

theorem move_sum {F G : I → ℝ} (hd : Summable G)
    (hf : ∀ k, |F k| ≤ C) (d : I) :
    (∑' k, (2*F k-F (k+d)-F (k-d))*G k) =
    (∑' k, F k*(2*G k-G (k+d)-G (k-d))) := by
  have hi (r : Equiv.Perm I) : Summable (fun k => F (r k)*G k) :=
    Summable.of_norm_bounded _ (hd.norm.mul_left C) (fun k => by rw [norm_mul,Real.norm_eq_abs (F _)];exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _))
  have hs : Summable (fun k => F k*G k) := hi (Equiv.refl _)
  let a := Equiv.addRight d
  have hp : Summable (fun k => F (k+d)*G k) := hi a
  have hm : Summable (fun k => F (k-d)*G k) := hi a.symm
  have hpr : HasSum (fun k => F k*G (k-d)) (∑' k, F (k+d)*G k) := by
    refine a.hasSum_iff.mp ?_
    simpa [a,Function.comp_def,sub_eq_add_neg] using hp.hasSum
  have hmr : HasSum (fun k => F k*G (k+d)) (∑' k, F (k-d)*G k) := by
    refine a.symm.hasSum_iff.mp ?_
    simpa [a,Function.comp_def,sub_eq_add_neg] using hm.hasSum
  have hl := (((hs.hasSum.mul_left 2).sub hp.hasSum).sub hm.hasSum)
  have hr := (((hs.hasSum.mul_left 2).sub hpr).sub hmr)
  have hx : HasSum (fun k => (2*F k-F (k+d)-F (k-d))*G k) _ := hl.congr_fun (fun k => by ring)
  rw [hx.tsum_eq]
  exact (hr.congr_fun (g := fun k => F k*(2*G k-G (k+d)-G (k-d))) (fun k => by ring)).tsum_eq.symm

end Critical.TwoLoop.Return.Difference
