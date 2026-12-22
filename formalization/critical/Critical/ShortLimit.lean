import Critical.ShortActual

/-! No moment assumption is needed to evaluate polynomial expressions
of the perturbation at a fixed positive cutoff. The deterministic bound
below is only used for integrability, never as a uniform estimate. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout RealAxis
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}

theorem coupling (b : Record.Band φ W N D ξ a) :
    b.p.g^2 ≤ 4*Real.pi^2/N := by
  have he : b.p.i.y = 2*Real.pi^2*(b.p.g⁻¹)^2 := b.p.i.reciprocal
  have hn := zero_lt_one.trans_le b.param.hn
  have hg := sq_pos_of_pos b.p.g_positive
  rw [inv_pow,← div_eq_mul_inv] at he
  have h := (le_div_iff₀ hg).mp (b.p.size.lower.trans_eq he)
  rw [le_div_iff₀ hn]
  linarith only [h]

variable (y : ShortAt b w)

/-- A run may start at a sample-dependent time. The upper endpoint
of the same run gives a common positive lower bound on that time. -/
theorem U_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖y.U ω‖ ≤ C := by
  let L := b.layers.layer
  let k := b.layers.k
  let t := HeatSymbol.time (b.β*N)
  have ht : 0 < t := HeatSymbol.time_pos _
  let M := ∑ i ∈ Finset.range y.m, 4*(L i).M/(L i).t
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (by norm_num) (L i).amplitude) (L i).time.le
  refine ⟨2^(k+1)/t + M,by positivity,?_⟩
  intro ω
  obtain ⟨p,-,-,⟨-,he⟩⟩ := y.run ω
  have hd : 1+10*b.layers.δ/2 ≤ 2 := by linarith only [p.small]
  have hr (j : ℕ) (hj : j ≤ k) : p.t j ≤ 2^j*p.τ := by
    induction j with
    | zero => rw [pow_zero,one_mul]; exact le_rfl
    | succ j ih =>
      have h := (p.times j hj).2.trans (mul_le_mul_of_nonneg_right hd (p.ht j).le)
      rw [pow_succ',mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (by norm_num))
  have hs : t ≤ 2^(k+1)*p.τ := by
    rw [pow_succ',mul_assoc]
    exact (he.trans (mul_le_mul_of_nonneg_right hd (p.ht k).le)).trans
      (mul_le_mul_of_nonneg_left (hr _ le_rfl) (by norm_num))
  have hv (j : ℕ) (hj : j ≤ k) :
      ‖(L j).start.V ω‖ ≤ 2^(k+1)/t +
        ∑ i ∈ Finset.range j, 4*(L i).M/(L i).t := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty,add_zero,le_div_iff₀ ht]
      refine (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans ?_
      rw [mul_left_comm]
      apply mul_le_of_le_one_right (by positivity)
      rw [mul_comm]
      exact p.clipped.trans (by norm_num)
    | succ j ih =>
      rw [show (L (j+1)).start.V ω = _ from p.potential_update j hj,
        Finset.sum_range_succ,← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hj)) (p.increment j hj))
  exact hv _ y.stop

theorem V_bound (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖(y.random hw h₁ z).V ω‖ ≤ C := by
  obtain ⟨M,hm,hM⟩ := y.U_bound
  let T := w^2/(10*b.layers.δ)
  have ht : 0 ≤ T := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) b.layers.aux.1.le)
  refine ⟨w^2*(M+M*T*M),by positivity,?_⟩
  intro ω
  change ‖ShortLift.V w (y.U ω) (y.G ω)‖ ≤ _
  refine (norm_smul_le ((w^2:ℝ):ℂ) (-y.U ω + y.U ω * y.G ω * y.U ω)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg w)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hM ω) ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (hM ω) (y.size ω hw) (norm_nonneg _) hm))
    (hM ω) (norm_nonneg _) (mul_nonneg hm ht))

end Critical.ShortTest.ShortAt
