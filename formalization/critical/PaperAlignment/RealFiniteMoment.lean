import PaperAlignment.RealFiniteHarmonic

/-! Exact finite harmonic evaluations before passing to the logarithmic moment. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Layer
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 420000
variable {n : ℕ} {u : ℝ}

def shrink (n : ℕ) (u : ℝ) := Real.exp (-(u/(n:ℝ)))
def moment (n : ℕ) (u : ℝ) := Real.log (1-shrink n u) * Real.exp (-u)

theorem shrink_lt (hn : 0 < n) (hu : 0 < u) : shrink n u < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

theorem moment_deriv (hn : 0 < n) (hu : 0 < u) :
    HasDerivAt (primitives n ∘ shrink n) (moment n u) u := by
  have hh : (0:ℝ) < n := by exact_mod_cast hn
  have hd : HasDerivAt (shrink n) (shrink n u * -(1/(n:ℝ))) u :=
    ((hasDerivAt_id' u).div_const (n:ℝ)).neg.exp
  have he : shrink n u ^ n = Real.exp (-u) := by
    rw [shrink,← Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ hh.ne']
  convert (primitives_deriv n (shrink_lt hn hu)).comp u hd using 1
  rw [moment,← he]
  have hr : shrink n u ^ (n-1) * shrink n u = shrink n u ^ n := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  nth_rw 1 [← hr]
  field_simp
  ring

theorem moment_nonpos (hn : 0 < n) (hu : 0 < u) : moment n u ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (sub_nonneg.mpr (shrink_lt hn hu).le)
      (sub_le_self _ (Real.exp_pos _).le)) (Real.exp_pos _).le

theorem moment_eval (hn : 0 < n) :
    IntegrableOn (moment n) (Ioi 0) ∧ (∫ u in Ioi 0, moment n u) =
      -(∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)) := by
  have hc : Continuous (primitives n ∘ shrink n) :=
    (primitives_cont n).comp (by unfold shrink; fun_prop)
  have ht : Tendsto (shrink n) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (by positivity : 0 < (n:ℝ))))
  have he := ((primitives_cont n).tendsto 0).comp ht
  have hd := fun (x : ℝ) (hx : x ∈ Ioi 0) => moment_deriv hn hx
  have hs := fun (x : ℝ) (hx : x ∈ Ioi 0) => moment_nonpos hn hx
  refine ⟨integrableOn_Ioi_deriv_of_nonpos hc.continuousWithinAt hd hs he,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonpos hc.continuousWithinAt hd hs he]
  simp [primitives,Function.comp,shrink]

end Critical.TwoLoop.Return.FinitePart.Layer
end
