import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

/-! Weak operator subsequence extraction for the bounded resolvents
along rare realizations, v9, §6. The Hilbert space is real, as in §7. -/

open Filter Function Set TopologicalSpace
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace FixedMass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem inner_operator_difference_le (A : H →L[ℝ] H) {B : ℝ} (hA : ‖A‖ ≤ B)
    (x x' y y' : H) :
    |⟪x, A y⟫_ℝ - ⟪x', A y'⟫_ℝ| ≤
      B * (‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖) := by
  have hEq : ⟪x, A y⟫_ℝ - ⟪x', A y'⟫_ℝ = ⟪x - x', A y⟫_ℝ + ⟪x', A (y - y')⟫_ℝ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  calc
    _ ≤ |⟪x - x', A y⟫_ℝ| + |⟪x', A (y - y')⟫_ℝ| := hEq ▸ abs_add_le _ _
    _ ≤ ‖x - x'‖ * (B * ‖y‖) + ‖x'‖ * (B * ‖y - y'‖) := by
      apply add_le_add <;> refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) <;>
        exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace H] in
private theorem exists_dense_operator_test_approximation {B : ℝ} (hB : 0 ≤ B)
    (d : ℕ → H) (hd : DenseRange d) (x y : H) {a : ℝ} (ha : 0 < a) :
    ∃ i j, ∀ T : H →L[ℝ] H, ‖T‖ ≤ B → dist ⟪x,T y⟫_ℝ ⟪d i,T (d j)⟫_ℝ ≤ a := by
  let D := (B + 1) * (‖x‖ + ‖y‖ + 1)
  let δ := min 1 (a/D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos ha hD)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδD : D * δ ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (min_le_right _ _)
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hd x δ hδ
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd y δ hδ
  have hx : ‖x - d i‖ ≤ δ := by rw [← dist_eq_norm]; exact hi.le
  have hy : ‖y - d j‖ ≤ δ := by rw [← dist_eq_norm]; exact hj.le
  have hxi : ‖d i‖ ≤ ‖x‖ + 1 := by
    have h := norm_add_le x (d i - x)
    rw [add_sub_cancel, norm_sub_rev] at h
    exact h.trans (add_le_add_left (hx.trans hδ1) _)
  refine ⟨i,j,fun T hT => ?_⟩
  rw [Real.dist_eq]
  refine (inner_operator_difference_le T hT x (d i) y (d j)).trans ?_
  calc
    _ ≤ B * (δ * ‖y‖ + (‖x‖ + 1) * δ) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        (mul_le_mul hxi hy (norm_nonneg _) (by positivity))) hB
    _ ≤ D * δ := by
      have h := mul_le_mul_of_nonneg_right (show B ≤ B + 1 from le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖ + 1) hδ.le)
      dsimp only [D]
      nlinarith only [h]
    _ ≤ _ := hδD

omit [CompleteSpace H] in
private theorem cauchy_inner_operator_of_dense {B : ℝ} (hB : 0 ≤ B)
    (A : ℕ → H →L[ℝ] H) (hA : ∀ n, ‖A n‖ ≤ B) (d : ℕ → H) (hd : DenseRange d)
    (hDense : ∀ i j, CauchySeq (fun n ↦ ⟪d i, A n (d j)⟫_ℝ)) (x y : H) :
    CauchySeq (fun n ↦ ⟪x, A n y⟫_ℝ) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨i,j,hApprox⟩ := exists_dense_operator_test_approximation hB d hd x y
    (show 0 < ε/4 by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hDense i j) (ε / 2) (by linarith)
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have he := dist_triangle4 ⟪x, A n y⟫_ℝ ⟪d i, A n (d j)⟫_ℝ ⟪d i, A m (d j)⟫_ℝ ⟪x, A m y⟫_ℝ
  have hRight : dist ⟪d i, A m (d j)⟫_ℝ ⟪x, A m y⟫_ℝ ≤ ε / 4 := by
    rw [dist_comm]; exact hApprox (A m) (hA m)
  exact he.trans_lt (by linarith only [hApprox (A n) (hA n), hN n hn m hm, hRight])

omit [CompleteSpace H] in
theorem tendsto_weak_real_operator_from_dense {I : Type*} (l : Filter I)
    (A : I → H →L[ℝ] H) (T : H →L[ℝ] H) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ᶠ i in l, ‖A i‖ ≤ B) (hT : ‖T‖ ≤ B) (d : ℕ → H) (hd : DenseRange d)
    (hDense : ∀ i j, Tendsto (fun n => ⟪d i,A n (d j)⟫_ℝ) l (𝓝 ⟪d i,T (d j)⟫_ℝ))
    (x y : H) : Tendsto (fun n => ⟪x,A n y⟫_ℝ) l (𝓝 ⟪x,T y⟫_ℝ) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨i,j,hApprox⟩ := exists_dense_operator_test_approximation hB d hd x y
    (show 0 < ε/4 by positivity)
  filter_upwards [hA,Metric.tendsto_nhds.1 (hDense i j) (ε/2) (half_pos hε)] with n hn hDense'
  have hLeft := hApprox (A n) hn
  have hRight : dist ⟪d i,T (d j)⟫_ℝ ⟪x,T y⟫_ℝ ≤ ε/4 := by
    rw [dist_comm]
    exact hApprox T hT
  refine (dist_triangle4 _ ⟪d i,A n (d j)⟫_ℝ ⟪d i,T (d j)⟫_ℝ _).trans_lt ?_
  linarith only [hLeft,hDense',hRight]

private theorem weak_operator_limit_of_dense {B : ℝ} (hB : 0 ≤ B)
    (A : ℕ → H →L[ℝ] H) (hA : ∀ n, ‖A n‖ ≤ B) (d : ℕ → H) (hd : DenseRange d)
    (hD : ∀ i j, CauchySeq (fun n ↦ ⟪d i, A n (d j)⟫_ℝ)) :
    ∃ R : H →L[ℝ] H, ‖R‖ ≤ B ∧
      ∀ x y, Tendsto (fun n ↦ ⟪x, A n y⟫_ℝ) atTop (𝓝 ⟪x, R y⟫_ℝ) := by
  classical
  let r (x y : H) := limUnder atTop (fun n ↦ ⟪x, A n y⟫_ℝ)
  have hR (x y : H) : Tendsto (fun n ↦ ⟪x, A n y⟫_ℝ) atTop (𝓝 (r x y)) := by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
      (cauchy_inner_operator_of_dense hB A hA d hd hD x y)
    have hl' : Tendsto (fun n ↦ ⟪x, A n y⟫_ℝ) atTop (𝓝 l) := hl
    rw [show r x y = l from hl'.limUnder_eq]
    exact hl'
  have hBound (x y : H) : |r x y| ≤ (B * ‖y‖) * ‖x‖ := by
    refine le_of_tendsto ((continuous_abs.tendsto _).comp (hR x y)) (Eventually.of_forall fun n ↦ ?_)
    have h := (abs_real_inner_le_norm x (A n y)).trans (mul_le_mul_of_nonneg_left
      (((A n).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _)))
      (norm_nonneg _))
    simpa only [mul_comm ‖x‖] using h
  let F (y : H) : NormedSpace.Dual ℝ H :=
    ({ toFun := fun x ↦ r x y
       map_add' := fun x x' ↦ tendsto_nhds_unique (hR (x + x') y) (by
         simpa only [inner_add_left] using (hR x y).add (hR x' y))
       map_smul' := fun a x ↦ tendsto_nhds_unique (hR (a • x) y) (by
         simpa only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul] using (hR x y).const_mul a) } :
      H →ₗ[ℝ] ℝ).mkContinuous (B * ‖y‖) (fun x ↦ by simpa only [Real.norm_eq_abs] using hBound x y)
  have hF (x y : H) : F y x = r x y := rfl
  have hFn (y : H) : ‖F y‖ ≤ B * ‖y‖ := (F y).opNorm_le_bound (mul_nonneg hB (norm_nonneg _))
    (fun x ↦ by rw [hF, Real.norm_eq_abs]; exact hBound x y)
  let D := InnerProductSpace.toDual ℝ H
  let R₀ (y : H) := D.symm (F y)
  have hPair (x y : H) : ⟪x, R₀ y⟫_ℝ = r x y := by
    calc
      _ = ⟪R₀ y, x⟫_ℝ := real_inner_comm _ _
      _ = D (R₀ y) x := InnerProductSpace.toDual_apply.symm
      _ = F y x := congrArg (fun z : NormedSpace.Dual ℝ H ↦ z x) (D.apply_symm_apply (F y))
      _ = _ := hF x y
  let Rlin : H →ₗ[ℝ] H :=
    { toFun := R₀
      map_add' := fun y y' ↦ ext_inner_left (𝕜 := ℝ) (fun x ↦ by
        rw [inner_add_right, hPair, hPair, hPair]
        exact tendsto_nhds_unique (hR x (y + y')) (by
          simpa only [map_add, inner_add_right] using (hR x y).add (hR x y')))
      map_smul' := fun a y ↦ ext_inner_left (𝕜 := ℝ) (fun x ↦ by
        rw [RingHom.id_apply, real_inner_smul_right, hPair, hPair]
        exact tendsto_nhds_unique (hR x (a • y)) (by
          simpa only [map_smul, real_inner_smul_right] using (hR x y).const_mul a)) }
  let R : H →L[ℝ] H := Rlin.mkContinuous B
    (fun y ↦ by change ‖D.symm (F y)‖ ≤ _; rw [D.symm.norm_map]; exact hFn y)
  refine ⟨R, R.opNorm_le_bound hB (fun y ↦ ?_), fun x y ↦ ?_⟩
  · change ‖D.symm (F y)‖ ≤ _
    rw [D.symm.norm_map]
    exact hFn y
  · change Tendsto _ _ (𝓝 ⟪x, R₀ y⟫_ℝ)
    rw [hPair]
    exact hR x y

theorem exists_weak_operator_family_subsequence_real [SeparableSpace H]
    {J : Type*} [Countable J] (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (A : J → ℕ → H →L[ℝ] H) (hA : ∀ j n, ‖A j n‖ ≤ B j) :
    ∃ (q : ℕ → ℕ) (R : J → H →L[ℝ] H), StrictMono q ∧
      ∀ j, ‖R j‖ ≤ B j ∧ ∀ x y, Tendsto (fun n ↦ ⟪x, A j (q n) y⟫_ℝ) atTop (𝓝 ⟪x, R j y⟫_ℝ) := by
  classical
  let d := TopologicalSpace.denseSeq H
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  let c (a : J × ℕ × ℕ) := ‖d a.2.1‖ * (B a.1 * ‖d a.2.2‖)
  let K := Set.pi univ (fun a : J × ℕ × ℕ ↦ Icc (-c a) (c a))
  let F (n : ℕ) (a : J × ℕ × ℕ) := ⟪d a.2.1, A a.1 n (d a.2.2)⟫_ℝ
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hF (n : ℕ) : F n ∈ K := by
    refine mem_pi.mpr fun a _ ↦ abs_le.mp ?_
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((A a.1 n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA a.1 n) (norm_nonneg _))
  obtain ⟨dLim, _hLim, q, hq, hqLim⟩ := hK.isSeqCompact hF
  have hD (j : J) (i k : ℕ) : CauchySeq (fun n ↦ ⟪d i, A j (q n) (d k)⟫_ℝ) :=
    ((continuous_apply (j, i, k)).continuousAt.tendsto.comp hqLim).cauchySeq
  choose R hR using fun j ↦ weak_operator_limit_of_dense (hB j) (A j ∘ q)
    (fun n ↦ hA j (q n)) d hd (hD j)
  exact ⟨q, R, hq, hR⟩

theorem exists_weak_operator_subsequence_real [SeparableSpace H]
    {B : ℝ} (hB : 0 ≤ B) (A : ℕ → H →L[ℝ] H) (hA : ∀ n, ‖A n‖ ≤ B) :
    ∃ (q : ℕ → ℕ) (R : H →L[ℝ] H), StrictMono q ∧ ‖R‖ ≤ B ∧
      ∀ x y, Tendsto (fun n ↦ ⟪x, A (q n) y⟫_ℝ) atTop (𝓝 ⟪x, R y⟫_ℝ) := by
  obtain ⟨q, R, hq, hR⟩ := exists_weak_operator_family_subsequence_real (J := Unit)
    (fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ A) (fun _ ↦ hA)
  exact ⟨q, R (), hq, (hR ()).1, (hR ()).2⟩

theorem exists_weak_vector_family_subsequence_real [SeparableSpace H]
    {J : Type*} [Countable J] (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (u : J → ℕ → H) (hU : ∀ j n, ‖u j n‖ ≤ B j) :
    ∃ (q : ℕ → ℕ) (v : J → H), StrictMono q ∧
      ∀ j, ‖v j‖ ≤ B j ∧ ∀ x, Tendsto (fun n => ⟪x,u j (q n)⟫_ℝ) atTop (𝓝 ⟪x,v j⟫_ℝ) := by
  by_cases hZero : ∀ j n, u j n = 0
  · refine ⟨id,fun _ => 0,strictMono_id,fun j => ⟨by simpa only [norm_zero] using hB j,fun x => ?_⟩⟩
    simpa only [hZero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ⟪x,0⟫_ℝ) atTop (𝓝 ⟪x,0⟫_ℝ))
  · push_neg at hZero
    obtain ⟨j₀,n₀,hn₀⟩ := hZero
    let g := ‖u j₀ n₀‖⁻¹ • u j₀ n₀
    have hg : ‖g‖ = 1 := by
      change ‖‖u j₀ n₀‖⁻¹ • u j₀ n₀‖ = 1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₀)]
    let A (j : J) (n : ℕ) : H →L[ℝ] H := (innerSL ℝ g).smulRight (u j n)
    have hA (j : J) (n : ℕ) : ‖A j n‖ ≤ B j := by
      refine (A j n).opNorm_le_bound (hB j) fun x => ?_
      change ‖⟪g,x⟫_ℝ • u j n‖ ≤ B j*‖x‖
      rw [norm_smul,mul_comm (B j)]
      have h := norm_inner_le_norm (𝕜 := ℝ) g x
      rw [hg,one_mul] at h
      exact mul_le_mul h (hU j n) (norm_nonneg _) (norm_nonneg _)
    obtain ⟨q,T,hq,hT⟩ := exists_weak_operator_family_subsequence_real B hB A hA
    refine ⟨q,fun j => T j g,hq,fun j => ⟨(T j).le_opNorm g |>.trans ?_,fun x => ?_⟩⟩
    · rw [hg,mul_one]
      exact (hT j).1
    · have hEq (n : ℕ) : A j n g = u j n := by
        change ⟪g,g⟫_ℝ • u j n = u j n
        rw [real_inner_self_eq_norm_sq,hg,one_pow,one_smul]
      simpa only [hEq] using (hT j).2 x g

theorem exists_weak_operator_and_square_subsequence_real [SeparableSpace H]
    {J : Type*} [Countable J] (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (A : J → ℕ → H →L[ℝ] H) (hA : ∀ j n, ‖A j n‖ ≤ B j) :
    ∃ (q : ℕ → ℕ) (R S : J → H →L[ℝ] H), StrictMono q ∧ ∀ j,
      ‖R j‖ ≤ B j ∧ ‖S j‖ ≤ B j ^ 2 ∧
      (∀ x y, Tendsto (fun n ↦ ⟪x, A j (q n) y⟫_ℝ) atTop (𝓝 ⟪x, R j y⟫_ℝ)) ∧
      (∀ x y, Tendsto (fun n ↦ ⟪x, (A j (q n) * A j (q n)) y⟫_ℝ) atTop (𝓝 ⟪x, S j y⟫_ℝ)) := by
  let C (a : J × Bool) := if a.2 then B a.1 ^ 2 else B a.1
  let D (a : J × Bool) (n : ℕ) := if a.2 then A a.1 n * A a.1 n else A a.1 n
  have hC (a : J × Bool) : 0 ≤ C a := by cases h : a.2 <;> simp [C, h, hB a.1, sq_nonneg]
  have hD (a : J × Bool) (n : ℕ) : ‖D a n‖ ≤ C a := by
    cases h : a.2
    · simpa [C, D, h] using hA a.1 n
    · simp only [C, D, h, if_true, pow_two]
      exact (norm_mul_le _ _).trans (mul_le_mul (hA a.1 n) (hA a.1 n) (norm_nonneg _) (hB a.1))
  obtain ⟨q, T, hq, hT⟩ := exists_weak_operator_family_subsequence_real C hC D hD
  refine ⟨q, (fun j ↦ T (j, false)), (fun j ↦ T (j, true)), hq, fun j ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa [C] using (hT (j, false)).1
  · simpa [C] using (hT (j, true)).1
  · simpa [D] using (hT (j, false)).2
  · simpa [D] using (hT (j, true)).2

end FixedMass
