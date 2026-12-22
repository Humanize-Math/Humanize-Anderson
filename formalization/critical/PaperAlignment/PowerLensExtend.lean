import PaperAlignment.EarlierFocusedClean
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m m' : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀}
    {X : α → ℂ} {Y : α × α → ℂ} {p : ℕ} {a r : ℝ}
set_option maxHeartbeats 920000

theorem lens_cond_shrink (hb : m' ≤ m) (hm : m ≤ m₀)
    (hi : Integrable X μ) (h : Bound μ 128 (fun z => X z - (μ[X | m']) z) r) :
    Bound μ 128 (fun z => X z - (μ[X | m]) z) (2*r) := by
  have he := (h.lift _ (first μ hm)).sub (h.lift _ (second μ hm)) (by decide)
  rw [←two_mul] at he
  refine jump_residual (he.major ((hi.1.comp_quasiMeasurePreserving
    (first μ hm).quasiMeasurePreserving).sub
    (hi.1.comp_quasiMeasurePreserving (second μ hm).quasiMeasurePreserving)) ?_) (by decide) hi
  filter_upwards [same μ hm (show Measurable[m] (μ[X | m']) from
    (stronglyMeasurable_condExp.mono hb).measurable)] with z hz
  change ‖X z.1 - X z.2‖ ≤ ‖X z.1 - (μ[X | m']) z.1 - (X z.2 - (μ[X | m']) z.2)‖
  rw [hz,sub_sub_sub_cancel_right]

variable {A H b D σ τ ρ K d : ℝ} {i j k : ℕ}

theorem lens_cond_inner {I : ℝ → MeasurableSpace α} (hI : ∀ u, I u ≤ m₀)
    (hH : 0 ≤ H) (hA : 6 ≤ A) (hK : 2 ≤ K)
    (hD : 4 ≤ D) (hb : 1 ≤ b) (hd : 0 ≤ d)
    (ht : 0 < τ) (hs : τ*b ≤ σ) (hr : τ ≤ ρ)
    (hcost : 2*(A^i+A^j+1)*Real.exp (τ*D) ≤ A^k)
    (hx : ∀ v : ℝ, 0 ≤ v → v ≤ d →
      Bound μ 128 X (A^i * Real.exp (-(σ*v))*H + Real.exp (-(K+4)*A)*H))
    (hy : ∀ v : ℝ, D ≤ v → v ≤ A^3 → d ≤ v/b →
      Bound μ 128 (fun z => X z - (μ[X | I v]) z)
        (A^j*Real.exp (-(ρ*v))*H+2*Real.exp (-(K+1)*A)*H)) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ A^3) :
    Bound μ 128 (fun z => X z - (μ[X | I u]) z)
      (A^k*Real.exp (-(τ*u))*H+2*Real.exp (-(K+1)*A)*H) := by
  have ha : 0 < A := by linarith only [hA]
  have hD₁ : 0 < D := by linarith only [hD]
  have he : 1 ≤ Real.exp (τ*D) := Real.one_le_exp_iff.mpr (by positivity)
  have hc : 2*(A^i+A^j+1) ≤ A^k := (le_mul_of_one_le_right (by positivity) he).trans hcost
  have hfar {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ d) (he' : τ*u-τ*D ≤ σ*v) :
      Bound μ 128 (fun z => X z - (μ[X | I u]) z)
        (A^k*Real.exp (-(τ*u))*H+2*Real.exp (-(K+1)*A)*H) := by
    refine (jump_cond_cost (hI u) (hx v hv hv')).mono ?_
    rw [mul_add,mul_assoc 2 (Real.exp (-(K+1)*A)) H]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [ha])) hH) (by norm_num))
    rw [←mul_assoc 2,←mul_assoc 2]
    refine mul_le_mul_of_nonneg_right ?_ hH
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost (Real.exp_pos _).le)
    rw [mul_assoc (2*_),←Real.exp_add]
    exact mul_le_mul (by gcongr;linarith only [show 0 ≤ A^j by positivity])
      (Real.exp_le_exp.mpr (by linarith only [he'])) (Real.exp_pos _).le (by positivity)
  rcases le_total u D with h|h
  · exact hfar le_rfl hd (by rw [mul_zero];exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h ht.le))
  rcases le_total d (u/b) with h'|h'
  · refine (hy u h hu' h').mono (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by linarith only [hc,show 0 ≤ A^i by positivity,show 0 ≤ A^j by positivity])
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr hu)))
      (Real.exp_pos _).le (by positivity)) hH
  have hb' := zero_lt_one.trans_le hb
  refine hfar (by positivity) h' ((sub_le_self _ (by positivity)).trans ?_)
  rw [←mul_div_assoc,le_div_iff₀ hb',mul_right_comm]
  exact mul_le_mul_of_nonneg_right hs hu


theorem lens_cond_outer {I : ℝ → MeasurableSpace α} (hI : ∀ u, I u ≤ m₀)
    (hm : Monotone I) (hH : 0 ≤ H) (hA : 6 ≤ A)
    (hK : K+2 ≤ τ*A^2) (hk : A^k ≤ Real.exp A)
    (hi : Integrable X μ)
    (h : ∀ u : ℝ, 0 ≤ u → u ≤ A^3 →
      Bound μ 128 (fun z => X z - (μ[X | I u]) z)
        (A^k*Real.exp (-(τ*u))*H+2*Real.exp (-(K+1)*A)*H)) (u : ℝ) (hu : 0 ≤ u) :
    Bound μ 128 (fun z => X z - (μ[X | I u]) z)
      (A^k*Real.exp (-(τ*u))*H+Real.exp (-K*A)*H) := by
  have ha : 0 < A := by linarith only [hA]
  have h₀ : 6 * Real.exp (-(K+1)*A) ≤ Real.exp (-K*A) :=
    (mul_le_mul_of_nonneg_right
      (show 6 ≤ Real.exp A by linarith only [hA,Real.add_one_le_exp A]) (Real.exp_pos _).le).trans_eq
        (by rw [←Real.exp_add];ring_nf)
  rcases le_total u (A^3) with h₁|h₁
  · exact (h u hu h₁).mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 6) (Real.exp_pos _).le).trans h₀) hH))
  refine (lens_cond_shrink (hm h₁) (hI u) hi (h _ (by positivity) le_rfl)).mono ?_
  have h₂ : A^k * Real.exp (-(τ*A^3)) ≤ Real.exp (-(K+1)*A) := by
    refine le_trans (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le) ?_
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hK ha.le])
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h₂ hH] :
      2 * (A^k*Real.exp (-(τ*A^3))*H+2*Real.exp (-(K+1)*A)*H) ≤ 6*Real.exp (-(K+1)*A)*H)
    ((mul_le_mul_of_nonneg_right h₀ hH).trans (le_add_of_nonneg_left (by positivity)))

end Critical.Tangent.Even.Pieces.Twin
end
