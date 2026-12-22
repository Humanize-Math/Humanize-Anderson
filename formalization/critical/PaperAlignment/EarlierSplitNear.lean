import PaperAlignment.EarlierSplitCoupled

/-! Two velocity-independent kernels with a pointwise small difference. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3200
set_option Elab.async false

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
local notation "L₂" => Lp ℂ 2 μ


variable [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace (S × S)]
local notation "πμ" => μ.prod μ

theorem correct_kernel (T : E →ₗ[ℝ] (S × S → ℂ)) {p : E → ℝ} (hp : Cost p)
    (L : E →ₗ[ℝ] ℂ) (h : ∀ x, Continuous (T x))
    {C : S × S → ℝ} (hC : Continuous C) (hn : ∀ u, 0 ≤ C u) (hs : ∀ u, C u.swap = C u)
    (hT : ∀ x, Hermitian (T x)) {b : S × S → ℂ} (hb : Integrable b πμ)
    (hL : ∀ x, ‖L x - (∫ u, b u*T x u ∂πμ)‖ ≤ 2*(obsSize μ C (T x) + p x)) :
    ∃ a : S × S → ℂ, Integrable a πμ ∧ (∀ u, ‖a u‖ ≤ 4*C u) ∧
      ∀ x, ‖L x - (∫ u, (b u+a u)*T x u ∂πμ)‖ ≤ 4*p x := by
  have hi {b : S × S → ℂ} (hb : Integrable b πμ) (x : E) :
      Integrable (fun u => b u*T x u) πμ := by
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (h x).continuousOn
    simpa only [mul_comm] using hb.bdd_mul (h x).aestronglyMeasurable ⟨B,fun u => hB u (mem_univ _)⟩
  let I : E →ₗ[ℝ] ℂ :=
    { toFun := fun x => ∫ u, b u*T x u ∂πμ
      map_add' := by
        intro x y
        simp only [map_add,Pi.add_apply,mul_add,integral_add (hi hb x) (hi hb y)]
      map_smul' := by
        intro c x
        simp only [map_smul,RingHom.id_apply,Pi.smul_apply,mul_smul_comm,integral_smul] }
  have hf (x : E) : ‖(L-I) x‖ ≤ (∫ u, 2*C u * ‖T x u‖ ∂πμ) + 2*p x := by
    refine (hL x).trans_eq ?_
    unfold obsSize
    rw [mul_add,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    ring
  obtain ⟨a,ha,ha',he⟩ := complex_kernel T (hp.factor (by norm_num : (0:ℝ) ≤ 2)) (L-I) h
    (continuous_const.mul hC) (fun u => mul_nonneg (by norm_num) (hn u))
      (fun u => by rw [hs]) hf
  refine ⟨a,ha,fun u => (ha' u).trans_eq (by ring),?_⟩
  intro x
  simp only [add_mul,integral_add (hi hb x) (hi ha x)]
  rw [←sub_sub]
  exact (he x (hT x)).trans_eq (by ring)

theorem near_kernel (T : E →ₗ[ℝ] (S × S → ℂ)) (V : F →ₗ[ℝ] (S × S → ℂ))
    {p : E → ℝ} {q : F → ℝ} (hp : Cost p) (hq : Cost q)
    (L : E →ₗ[ℝ] ℂ) (M : F →ₗ[ℝ] ℂ) (h : ∀ x, Continuous (T x)) (h' : ∀ y, Continuous (V y))
    {D C : S × S → ℝ} (hD : Continuous D) (hn : ∀ u, 0 ≤ D u) (hs : ∀ u, D u.swap = D u)
    (hC : Continuous C) (hn' : ∀ u, 0 ≤ C u) (hs' : ∀ u, C u.swap = C u)
    (hT : ∀ x, Hermitian (T x)) (hV : ∀ y, Hermitian (V y))
    (hL : ∀ x y, ‖L x - M y‖ ≤ obsSize μ D (T x - V y) +
      ((obsSize μ C (T x) + p x) + (obsSize μ C (V y) + q y))) :
    ∃ b b' : S × S → ℂ, Integrable b πμ ∧ Integrable b' πμ ∧
      (∀ u, ‖b u‖ ≤ 2*D u + 4*C u ∧ ‖b' u‖ ≤ 2*D u + 4*C u ∧ ‖b u-b' u‖ ≤ 8*C u) ∧
      (∀ x, ‖L x - (∫ u, b u*T x u ∂πμ)‖ ≤ 4*p x) ∧
      (∀ y, ‖M y - (∫ u, b' u*V y u ∂πμ)‖ ≤ 4*q y) := by
  obtain ⟨b,hb,hb',h₀,h₁⟩ := joint_kernel T V hp hq L M h h' hD hn hs hC hn' hT hV hL
  obtain ⟨a,ha,ha',ha₀⟩ := correct_kernel T hp L h hC hn' hs' hT hb h₀
  obtain ⟨d,hd,hd',hd₀⟩ := correct_kernel V hq M h' hC hn' hs' hV hb h₁
  refine ⟨fun u => b u+a u,fun u => b u+d u,hb.add ha,hb.add hd,?_,ha₀,hd₀⟩
  intro u
  refine ⟨(norm_add_le _ _).trans (add_le_add (hb' _) (ha' _)),
    (norm_add_le _ _).trans (add_le_add (hb' _) (hd' _)),?_⟩
  rw [add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (ha' _) (hd' _)).trans_eq (by ring))

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
