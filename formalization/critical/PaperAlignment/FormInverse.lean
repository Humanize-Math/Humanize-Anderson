import PaperAlignment.FormEnergy

/-! Construction of the two comparison inverses by coercivity on H¹.
Their existence and the form estimates are independent of any limiting
screening operators. -/
noncomputable section
namespace Critical.Form
open FixedMass PAM4D MeasureTheory InnerProductSpace
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2400

variable {s κ : ℝ} {h : H} (hs : 0 < s) (hs' : s ≤ 1) (hk : 0 < κ)
    (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)

include hs' hk hk' hh in
theorem lower (x : V) : κ / 2 * ‖x‖^2 ≤ Q hs h x x := by
  apply le_trans _ (small hs hk' hh x)
  linarith only [mul_le_mul_of_nonneg_left (free_bound hs hs' x) hk.le]

include hk hh in
theorem upper (x : V) : Q hs h x x ≤ (2+s⁻¹) * ‖x‖^2 := by
  have hp := potential_pairing_abs_le (Lp.memLp h) (four x)
  rw [square,Real.sqrt_sq (norm_nonneg _)] at hp
  have hm := mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith))) (Real.sqrt_nonneg (∫ z, (value x z)^4))
  have ht := (talenti_sharp_sobolev_four (value x) (fun i => grad i x) (Lp.memLp _)
    (fun i => Lp.memLp (grad i x)) (weak x)).2
  have hv := (abs_le.mp (hp.trans (hm.trans ht))).1
  have hc : ⟪value x,rareEuclideanCorrection hs (value x)⟫_ℝ ≤ s⁻¹ * ‖value x‖^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have hC := (rareEuclideanCorrection hs).le_of_opNorm_le (rareEuclideanCorrection_norm_le hs) (value x)
    exact (mul_le_mul_of_nonneg_left hC (norm_nonneg _)).trans_eq (by ring)
  rw [diagonal,norm_sq]
  linarith only [hv,hc,sq_nonneg ‖value x‖,mul_nonneg (inv_nonneg.mpr hs.le) (grad_nonneg x)]

include hs' hk hk' hh in
theorem bound (x y : V) : ‖Q hs h x y‖ ≤ (2+s⁻¹) * ‖x‖ * ‖y‖ := by
  let A := Q hs h
  have hpos (z : V) : 0 ≤ A z z := le_trans (by positivity) (lower hs hs' hk hk' hh z)
  by_cases hx : x = 0
  · simp [hx]
  have px : 0 < A x x := lt_of_lt_of_le (by positivity) (lower hs hs' hk hk' hh x)
  have hp := hpos (A x x • y - A x y • x)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hp
  rw [show A y x = A x y from Q_symm _ _ _ _] at hp
  have hh' : A x y ^ 2 ≤ A x x * A y y := by
    apply le_of_mul_le_mul_left _ px
    linarith only [hp]
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  exact (hh'.trans (mul_le_mul (upper hs hk hh x) (upper hs hk hh y)
    (hpos y) (by positivity))).trans_eq (by ring)

/-- Real Lax–Milgram, by closed range and the triviality of the
orthogonal complement. -/
private theorem represent {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [CompleteSpace D] (A : D →L[ℝ] D →L[ℝ] ℝ) {a : ℝ} (ha : 0 < a)
    (hA : ∀ x, a * ‖x‖^2 ≤ A x x) :
    ∃ B : D ≃L[ℝ] D, ∀ x y, A (B x) y = ⟪x,y⟫_ℝ := by
  let T : D →L[ℝ] D := continuousLinearMapOfBilin (𝕜 := ℝ) A
  have eq (x y : D) : ⟪T x,y⟫_ℝ = A x y := continuousLinearMapOfBilin_apply A x y
  have hl (x : D) : a * ‖x‖ ≤ ‖T x‖ := by
    by_cases h : x = 0
    · simp [h]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
    rw [mul_assoc, ← sq]
    exact (hA x).trans ((eq x x).symm.le.trans (real_inner_le_norm _ _))
  have hal : AntilipschitzWith a⁻¹.toNNReal T := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    rw [Real.coe_toNNReal _ (by positivity),inv_mul_eq_div,le_div_iff₀ ha,mul_comm]
    exact hl x
  have hc := hal.isClosed_range T.uniformContinuous
  letI : CompleteSpace (LinearMap.range (T : D →ₗ[ℝ] D)) := hc.completeSpace_coe
  have htop : LinearMap.range (T : D →ₗ[ℝ] D) = ⊤ := by
    rw [← (LinearMap.range (T : D →ₗ[ℝ] D)).orthogonal_orthogonal]
    apply Submodule.eq_top_iff'.mpr
    intro v w hw
    have hz : ⟪T w,w⟫_ℝ = 0 := hw _ ⟨w,rfl⟩
    rw [eq] at hz
    have hw' : w = 0 := by
      by_contra hn
      exact (lt_of_lt_of_le (show 0 < a * ‖w‖ ^ 2 by positivity) (hA w)).ne hz.symm
    rw [hw',inner_zero_left]
  let e := ContinuousLinearEquiv.ofBijective T (by rw [LinearMapClass.ker_eq_bot]; exact hal.injective) htop
  refine ⟨e.symm,fun x y => ?_⟩
  rw [← eq,show T (e.symm x) = x from e.apply_symm_apply x]

def Solves (U : H →L[ℝ] V) : Prop :=
  ∀ (f : H) (z : V), Q hs h (U f) z = ⟪f,value z⟫_ℝ

include hs' hk hk' hh in
theorem exists_inverse : ∃ U : H →L[ℝ] V, Solves (h := h) hs U := by
  let A := (Q hs h).mkContinuous₂ (2+s⁻¹) (bound hs hs' hk hk' hh)
  obtain ⟨B,hB⟩ := represent A (show 0 < κ/2 by positivity) (lower hs hs' hk hk' hh)
  refine ⟨B.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint value),fun f z => ?_⟩
  exact (hB _ z).trans (ContinuousLinearMap.adjoint_inner_left value z f)

end Critical.Form