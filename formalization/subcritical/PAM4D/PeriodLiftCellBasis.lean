import PAM4D.PeriodLiftCellExpansion
import PAM4D.TorusFourierBasis

/-! Physical L² Fourier basis on a periodic fundamental cell in any
finite dimension. Lebesgue volume is used without renormalization. -/

open AddCircle Filter Function MeasureTheory Set Submodule
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Topology SchwartzMap

noncomputable section

namespace PAM4D

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

abbrev PeriodLiftTorus (n : ℕ) (L : ℝ) := Fin n → AddCircle L

def periodLiftProjection (L : ℝ) (x : Coordinates n) : PeriodLiftTorus n L := fun i => x i

theorem periodLiftProjection_measurePreserving (n : ℕ) (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (periodLiftProjection L) (periodLiftCellMeasure (n := n) L) volume := by
  have h (i : Fin n) : MeasurePreserving (fun x : ℝ => (x : AddCircle L))
      (volume.restrict (Ico (0 : ℝ) L)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk L 0
  have hp := measurePreserving_pi (fun _ : Fin n => volume.restrict (Ico (0 : ℝ) L))
    (fun _ : Fin n => (volume : Measure (AddCircle L))) h
  unfold periodLiftCellMeasure
  rwa [periodCell_eq_pi (Fact.out : 0 < L),
    volume_pi, Measure.restrict_pi_pi]

def periodLiftRepresentative (L : ℝ) [Fact (0 < L)] (x : PeriodLiftTorus n L) : Coordinates n :=
  fun j => (AddCircle.measurableEquivIco L 0 (x j) : ℝ)

theorem periodLiftRepresentative_measurable (n : ℕ) (L : ℝ) [Fact (0 < L)] :
    Measurable (periodLiftRepresentative (n := n) L) := by
  exact measurable_pi_lambda _ fun j => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco L 0).measurable.comp (measurable_pi_apply j))

theorem periodLiftRepresentative_projection (x : Coordinates n)
    (hx : x ∈ periodCell L) : periodLiftRepresentative L (periodLiftProjection L x) = x := by
  rw [periodCell_eq_pi (Fact.out : 0 < L)] at hx
  funext j
  have hM : x j ∈ Ico (0 : ℝ) L := (mem_pi.mp hx) j (mem_univ _)
  let a : Ico (0 : ℝ) (0+L) := ⟨x j, by simpa only [zero_add] using hM⟩
  change ((AddCircle.measurableEquivIco L 0) ((AddCircle.measurableEquivIco L 0).symm a) : ℝ) = x j
  rw [MeasurableEquiv.apply_symm_apply]

theorem periodLiftRepresentative_measurePreserving (n : ℕ) (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (periodLiftRepresentative L) (volume : Measure (PeriodLiftTorus n L))
      (periodLiftCellMeasure L) := by
  have hp := periodLiftProjection_measurePreserving n L
  have hr := periodLiftRepresentative_measurable n L
  refine ⟨hr,?_⟩
  rw [← hp.map_eq, Measure.map_map hr hp.measurable]
  have he : (periodLiftRepresentative L ∘ periodLiftProjection L) =ᵐ[periodLiftCellMeasure (n := n) L] id :=
    (ae_restrict_mem (periodCell_measurable (Fact.out : 0 < L))).mono
      fun x hx => periodLiftRepresentative_projection x hx
  rw [Measure.map_congr he, Measure.map_id]

def periodLiftCellIsometry (n : ℕ) (L : ℝ) [Fact (0 < L)] :
    Lp ℂ 2 (volume : Measure (PeriodLiftTorus n L)) ≃ₗᵢ[ℂ] Lp ℂ 2 (periodLiftCellMeasure (n := n) L) := by
  let P : Lp ℂ 2 (volume : Measure (PeriodLiftTorus n L)) →ₗᵢ[ℂ]
      Lp ℂ 2 (periodLiftCellMeasure (n := n) L) :=
    Lp.compMeasurePreservingₗᵢ ℂ (periodLiftProjection L) (periodLiftProjection_measurePreserving n L)
  refine LinearIsometryEquiv.ofSurjective P ?_
  intro f
  let q := periodLiftRepresentative (n := n) L
  let p := periodLiftProjection (n := n) L
  have hq := periodLiftRepresentative_measurePreserving n L
  have hp := periodLiftProjection_measurePreserving n L
  let g := Lp.compMeasurePreserving q hq f
  refine ⟨g,Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving g hp,
    hp.quasiMeasurePreserving.ae_eq (Lp.coeFn_compMeasurePreserving f hq),
    ae_restrict_mem (periodCell_measurable (Fact.out : 0 < L))] with x hx hqX hcell
  rw [show P g x = g (p x) from hx, show g (p x) = f (q (p x)) from hqX]
  change f (periodLiftRepresentative L (periodLiftProjection L x)) = f x
  rw [periodLiftRepresentative_projection x hcell]

private def periodLiftMonomial (k : Grid n) : C(PeriodLiftTorus n L, ℂ) where
  toFun x := ∏ j, fourier (k j) (x j)
  continuous_toFun := continuous_finset_prod _ (fun j _ =>
    (fourier (k j)).continuous.comp (continuous_apply j))

private def periodLiftStarAlgebra (n : ℕ) (L : ℝ) :
    StarSubalgebra ℂ C(PeriodLiftTorus n L, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range periodLiftMonomial)
  star_mem' := by
    show Algebra.adjoin ℂ (range (periodLiftMonomial (L := L) (n := n))) ≤
      star (Algebra.adjoin ℂ (range (periodLiftMonomial (L := L) (n := n))))
    refine Algebra.adjoin_le ?_
    rintro - ⟨k, rfl⟩
    refine Algebra.subset_adjoin ⟨-k,?_⟩
    ext x
    simp [periodLiftMonomial, fourier_neg, map_prod]

private theorem periodLiftMonomial_dense :
    (span ℂ (range (periodLiftMonomial (n := n) (L := L)))).topologicalClosure = ⊤ := by
  have hSpan : (periodLiftStarAlgebra n L).toSubalgebra.toSubmodule =
      span ℂ (range (periodLiftMonomial (n := n) (L := L))) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Subset.trans ?_ subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_ hx
    · ext x₀
      simp [periodLiftMonomial, fourier_zero]
    · rintro - - - - ⟨k, rfl⟩ ⟨l, rfl⟩
      refine ⟨k+l,?_⟩
      ext x₀
      simp [periodLiftMonomial, fourier_add, Finset.prod_mul_distrib]
  have hSep : (periodLiftStarAlgebra n L).SeparatesPoints := by
    classical
    intro x y hxy
    obtain ⟨j,hj⟩ := not_forall.mp (fun h : ∀ j : Fin n, x j = y j => hxy (funext h))
    let k : Grid n := fun i => if i=j then 1 else 0
    refine ⟨_,⟨periodLiftMonomial k, Algebra.subset_adjoin ⟨k,rfl⟩, rfl⟩,?_⟩
    have hv (z : PeriodLiftTorus n L) : periodLiftMonomial k z = fourier 1 (z j) := by
      change (∏ i, fourier (k i) (z i)) = _
      rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [k]
      · intro i _ hi
        simp [k, hi, fourier_zero]
    dsimp only
    rw [hv,hv,fourier_one,fourier_one]
    exact fun h => hj (injective_toCircle (Fact.out : 0 < L).ne' (Subtype.coe_injective h))
  rw [← hSpan]
  exact congrArg (fun A : StarSubalgebra ℂ C(PeriodLiftTorus n L, ℂ) =>
    A.toSubalgebra.toSubmodule) (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hSep)

private def periodLiftTorusMode (L : ℝ) [Fact (0 < L)] (k : Grid n) :
    Lp ℂ 2 (volume : Measure (PeriodLiftTorus n L)) :=
  (Real.sqrt (L⁻¹ ^ n) : ℂ) • ContinuousMap.toLp (E := ℂ) 2 volume ℂ (periodLiftMonomial k)

private theorem periodLiftTorusMode_coe (k : Grid n) :
    ((periodLiftTorusMode L k : Lp ℂ 2 (volume : Measure (PeriodLiftTorus n L))) : PeriodLiftTorus n L → ℂ) =ᵐ[volume]
      fun x => (Real.sqrt (L⁻¹ ^ n) : ℂ) * ∏ j, fourier (k j) (x j) := by
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (L⁻¹ ^ n) : ℝ) : ℂ)
      (ContinuousMap.toLp (E := ℂ) 2 volume ℂ (periodLiftMonomial (L := L) k)),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure (PeriodLiftTorus n L))
      (periodLiftMonomial k)] with x hx hx'
  rw [show periodLiftTorusMode L k x = _ from hx, Pi.smul_apply, hx', smul_eq_mul]
  rfl

private theorem periodLift_circle_fourier_inner_integral (i j : ℤ) :
    (∫ x : AddCircle L, conj (fourier i x) * fourier j x) =
      if i = j then (L : ℂ) else 0 := by
  have ho := orthonormal_iff_ite.mp (orthonormal_fourier (T := L)) i j
  rw [ContinuousMap.inner_toLp] at ho
  simp_rw [mul_comm ((fourier j) _) _] at ho
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
  rw [ho, Complex.real_smul]
  split <;> simp

private theorem periodLiftTorusMode_orthonormal :
    Orthonormal ℂ (periodLiftTorusMode L (n := n)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [L2.inner_def]
  let F (d : Fin n) (x : AddCircle L) := conj (fourier (i d) x) * fourier (j d) x
  have he : (∫ x, ⟪periodLiftTorusMode L i x, periodLiftTorusMode L j x⟫_ℂ) =
      ((Real.sqrt (L⁻¹ ^ n) : ℝ) : ℂ) ^ 2 * ∫ x : PeriodLiftTorus n L, ∏ d, F d (x d) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [periodLiftTorusMode_coe (L := L) i, periodLiftTorusMode_coe (L := L) j] with x hi hj
    rw [hi, hj, RCLike.inner_apply', map_mul, map_prod]
    simp only [Complex.conj_ofReal, F, Finset.prod_mul_distrib]
    ring
  rw [he, integral_fintype_prod_eq_prod]
  simp_rw [F, periodLift_circle_fourier_inner_integral]
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hL : 0 < L := Fact.out
    have hreal : (Real.sqrt (L⁻¹ ^ n)) ^ 2 * L ^ n = 1 := by
      rw [Real.sq_sqrt (by positivity), ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]
    exact_mod_cast hreal
  · obtain ⟨d,hd⟩ := not_forall.mp (fun h : ∀ d : Fin n, i d = j d => hij (funext h))
    rw [if_neg hij, Finset.prod_eq_zero (Finset.mem_univ d) (if_neg hd), mul_zero]

private theorem periodLiftTorusMode_dense :
    (span ℂ (range (periodLiftTorusMode L (n := n)))).topologicalClosure = ⊤ := by
  have hDense := (ContinuousMap.toLp_denseRange ℂ (volume : Measure (PeriodLiftTorus n L)) ℂ
    (p := 2) (by norm_num)).topologicalClosure_map_submodule (periodLiftMonomial_dense (L := L) (n := n))
  rw [map_span] at hDense
  apply top_unique
  rw [← hDense]
  apply Submodule.topologicalClosure_mono
  apply span_le.mpr
  rintro x ⟨y,⟨k,rfl⟩,rfl⟩
  let c : ℂ := Real.sqrt (L⁻¹ ^ n)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (pow_pos (inv_pos.mpr (Fact.out : 0 < L)) _)).ne'
  have he : ContinuousMap.toLp (E := ℂ) 2 volume ℂ (periodLiftMonomial (L := L) k) =
      c⁻¹ • periodLiftTorusMode L k := by
    rw [periodLiftTorusMode, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hc, one_smul]
  change ContinuousMap.toLp (E := ℂ) 2 volume ℂ (periodLiftMonomial (L := L) k) ∈ _
  rw [he]
  exact Submodule.smul_mem _ _ (subset_span (mem_range_self k))

def periodLiftCellFourierBasis (n : ℕ) (L : ℝ) [Fact (0 < L)] :
    HilbertBasis (Grid n) ℂ (Lp ℂ 2 (periodLiftCellMeasure (n := n) L)) := by
  let b : HilbertBasis (Grid n) ℂ (Lp ℂ 2 (volume : Measure (PeriodLiftTorus n L))) :=
    HilbertBasis.mk periodLiftTorusMode_orthonormal periodLiftTorusMode_dense.ge
  exact ⟨(periodLiftCellIsometry n L).symm.trans b.repr⟩

theorem periodLiftCellFourierBasis_coe (k : Grid n) :
    ((periodLiftCellFourierBasis n L k : Lp ℂ 2 (periodLiftCellMeasure (n := n) L)) : Coordinates n → ℂ)
      =ᵐ[periodLiftCellMeasure L] fun x =>
        (Real.sqrt (L⁻¹ ^ n) : ℂ) * periodLiftCharacter (gridPoint (2*Real.pi/L) k) x := by
  let e := periodLiftCellIsometry n L
  have hb : periodLiftCellFourierBasis n L k = e (periodLiftTorusMode L k) := by
    change e ((HilbertBasis.mk periodLiftTorusMode_orthonormal periodLiftTorusMode_dense.ge) k) = _
    rw [HilbertBasis.coe_mk]
  rw [hb]
  let p := periodLiftProjection (n := n) L
  have hp := periodLiftProjection_measurePreserving n L
  have he (f : Lp ℂ 2 (volume : Measure (PeriodLiftTorus n L))) :
      e f = Lp.compMeasurePreserving p hp f := by
    unfold e periodLiftCellIsometry
    dsimp only
    rw [LinearIsometryEquiv.coe_ofSurjective]
    rfl
  rw [he]
  filter_upwards [Lp.coeFn_compMeasurePreserving (periodLiftTorusMode L k) hp,
    hp.quasiMeasurePreserving.ae_eq (periodLiftTorusMode_coe (L := L) k)] with x hx hx'
  rw [hx, hx']
  simp only [Function.comp_apply, periodLiftProjection]
  congr 1
  simp only [fourier_coe_apply, periodLiftCharacter, ← Complex.exp_sum]
  congr 1
  simp only [gridPoint, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem periodLift_pairing_tsum {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {F : Coordinates n → ℂ} (hF : Measurable F)
    (hp : ∀ x (m : Grid n), F (x + gridPoint L m) = F x)
    {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (η : 𝓢(Coordinates n, ℂ)) (u : Coordinates n) :
    ∃ hF₂ : MemLp F 2 (periodLiftCellMeasure L),
      HasSum (fun k : Grid n =>
        (Real.sqrt (L⁻¹ ^ n) : ℂ) * periodLiftSpatialFourier η (gridPoint (2*Real.pi/L) k - u) *
          (periodLiftCellFourierBasis n L).repr (hF₂.toLp F) k)
      (∫ x, periodLiftCharacter (-u) x * η x * F x) :=
  periodLift_pairing_tsum_of_hilbertBasis hL hF hp hM η u
    (periodLiftCellFourierBasis n L) periodLiftCellFourierBasis_coe

end PAM4D
