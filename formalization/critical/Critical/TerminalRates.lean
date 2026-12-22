import Critical.Window

/-!
Numerical bounds at the last dyadic scale. The terminal scale N is
allowed to be any real number in L/2 < N ≤ L. The eventual estimates
are uniform in this choice and in the bounded mass displacement.
-/

noncomputable section
namespace Critical
open Filter Topology FixedMass

theorem Cutoff.reciprocal (i : Cutoff) :
    i.y = 2*Real.pi^2 * ((coupling i.strength i.ε)⁻¹)^2 := by
  change 2*Real.pi^2 * i.length / i.strength^2 =
    2*Real.pi^2 * ((i.strength / Real.sqrt i.length)⁻¹)^2
  rw [inv_div,div_pow,Real.sq_sqrt i.length_pos.le,mul_div_assoc]

private theorem terminal_bounds {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, 2 ≤ i.length ∧ 2*Real.pi^2 ≤ i.y ∧ i.y ≤ 2*i.length := by
  have he := (Cutoff.tendsto_iff.mp
    (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).2
  have hL := Cutoff.length_tendsto (u := u)
  filter_upwards [hL.eventually (eventually_ge_atTop 2),
    hL.eventually (eventually_ge_atTop (2*Real.pi^2 - u + 1)),
    hL.eventually (eventually_ge_atTop (4*(u+1))),
    he.eventually (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)]
      with i h₀ h₁ h₂ h₃
  change i.y - (i.length + 21/32 * Real.log i.length + u) ∈ Set.Ioo (-1:ℝ) 1 at h₃
  refine ⟨h₀,?_,?_⟩
  · have hh := Real.log_nonneg (show 1 ≤ i.length by linarith only [h₀])
    linarith only [hh,h₁,h₃.1]
  · linarith only [h₀,h₂,h₃.2,Real.log_le_sub_one_of_pos i.length_pos]

/-- At the last scale the physical Gaussian translation has positive
amplitude at most one, with reciprocal below every exponential rate. -/
theorem terminal_rates {u β : ℝ} (hb : 0 < β) :
    ∀ᶠ i in Cutoff.approach u, ∀ N : ℝ, N ≤ i.length → i.length < 2*N →
      1 ≤ N ∧ 0 < coupling i.strength i.ε ∧ coupling i.strength i.ε ≤ 1 ∧
        (coupling i.strength i.ε)⁻¹ ≤ Real.exp (β*N) := by
  filter_upwards [terminal_bounds (u := u),
    (Cutoff.length_tendsto (u := u)).eventually (eventually_ge_atTop (8/β^2))]
    with i hi hL
  rintro N _ hn
  obtain ⟨h₀,h₁,h₂⟩ := hi
  have hN : 1 ≤ N := by linarith only [hn,h₀]
  have hN' := zero_lt_one.trans_le hN
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he : i.y = 2*Real.pi^2 * (g⁻¹)^2 := i.reciprocal
  rw [he] at h₁ h₂
  refine ⟨hN,hg,?_,?_⟩
  · have h : (1:ℝ)^2 ≤ (g⁻¹)^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi^2 by positivity)
      simpa only [one_pow,mul_one] using h₁
    exact (one_le_inv₀ hg).mp (le_of_sq_le_sq h (inv_nonneg.mpr hg.le))
  · have hp : 1 ≤ 2*Real.pi^2 := by
      nlinarith only [Real.one_le_pi_div_two]
    have h₃ : (g⁻¹)^2 ≤ 4*N :=
      (le_mul_of_one_le_left (sq_nonneg _) hp).trans
        (h₂.trans (by linarith only [hn]))
    have h₄ : 4 ≤ β^2*N := by
      have hh := (div_le_iff₀ (sq_pos_of_pos hb)).mp hL
      linarith only [hh,mul_le_mul_of_nonneg_right hn.le (sq_nonneg β)]
    have h₅ : 4*N ≤ (β*N)^2 := by
      rw [mul_pow, sq N, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₄ hN'.le
    exact (le_of_sq_le_sq (h₃.trans h₅) (mul_pos hb hN').le).trans
      (by linarith only [Real.add_one_le_exp (β*N)])

/-- Absorb the counterterm and the full bounded displacement into
the margin in the high-energy counting estimate. -/
theorem mass_envelope {u : ℝ} (B R : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ N : ℝ, N ≤ i.length → i.length < 2*N →
      ∀ c a : ℝ, |c| ≤ B * Real.exp (2*i.length) → |a| ≤ R →
        |(c+i.width*a)-1| ≤ Real.exp (6*N)/2 := by
  filter_upwards [(Cutoff.length_tendsto (u := u)).eventually
      (eventually_ge_atTop (2*(|B|+|R|+1))),
    (Cutoff.width_tendsto (u := u)).eventually (gt_mem_nhds zero_lt_one)] with i hi hw
  intro N _ hn c a hc ha
  have hN : 0 < N := by linarith only [hn,i.length_pos]
  have h4 : 1 ≤ Real.exp (4*N) := Real.one_le_exp_iff.mpr (by positivity)
  have hc' : |c| ≤ |B| * Real.exp (4*N) := by
    refine hc.trans ((mul_le_mul_of_nonneg_right (le_abs_self B)
      (Real.exp_pos _).le).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hn])) (abs_nonneg _)
  have ha' : |i.width*a| ≤ |R| * Real.exp (4*N) := by
    rw [abs_mul,abs_of_pos i.width_pos,mul_comm]
    exact mul_le_mul (ha.trans (le_abs_self _)) (hw.le.trans h4) i.width_pos.le (abs_nonneg _)
  have h2 : 2*(|B|+|R|+1) ≤ Real.exp (2*N) := by
    linarith only [hi,hn,Real.add_one_le_exp (2*N)]
  refine (abs_sub _ _).trans ((add_le_add (abs_add _ _) le_rfl).trans ?_)
  rw [abs_one,show 6*N = 2*N+4*N by ring,Real.exp_add]
  linarith only [hc',ha',h4,mul_le_mul_of_nonneg_right h2 (Real.exp_pos (4*N)).le]

end Critical
