import FixedMass.PhysicalInitialTruncationLocality
import FixedMass.NonlinearBernsteinLocalApprox

/-! Coloured two-sided Bernstein bound for the actual unbounded initial
truncation error of v9, §5.2. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem sum_physicalInitialTruncationCells_eq_diagonal_pairing
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {N : ℕ} (hN₀ : 0 < N) (B strength ε : ℝ) (ψ : C(UnitTorus, ℝ)) (ω : Ω) :
    (∑ u, physicalInitialTruncationCell φ W B strength ε ψ (unitCoarseGridSource N u) ω) =
      ∫ x, ψ x * physicalInitialTruncationError φ W B strength ε ω x := by
  let F (x : UnitTorus) := ψ x * physicalInitialTruncationError φ W B strength ε ω x
  have hξ : Continuous (fun x ↦ (φ.sample W ε ω x).re) :=
    Complex.continuous_re.comp (φ.sample W ε ω).continuous
  have hG : Continuous (fun x ↦ coupling strength ε*(φ.sample W ε ω x).re) :=
    continuous_const.mul hξ
  have hF : Continuous F :=
    ψ.continuous.mul ((continuous_const.max (continuous_const.min hG)).sub hG)
  have hI : Integrable F (volume : Measure UnitTorus) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN₀
  have hU : (⋃ u, unitCoarseGridSource N u) = (univ : Set UnitTorus) :=
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr (hCover x)
  have h := integral_iUnion (fun u ↦ measurableSet_unitCoarseGridSource N u) hDis hI.integrableOn
  simpa only [tsum_fintype,hU,Measure.restrict_univ,physicalInitialTruncationCell,F] using h.symm

set_option maxHeartbeats 2600000 in
theorem exists_measure_physicalInitialTruncationCellSum_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N n b : ℕ} (hN₀ : 0 < N),
      ∀ {ε strength r H τ : ℝ}, (0 < ε) → ε < 1 → 0 < strength → 0 < r → 0 < H → 0 < τ →
      ε*(2*(φ.radius+3)) < 1 → 1/(N : ℝ) ≤ c*ε → c*ε ≤ r →
      2*(1/(2*(N : ℝ))+ε*φ.radius) ≤ (b : ℝ)/(N : ℝ) →
      ∀ (ψ : C(UnitTorus, ℝ)), (∀ x, |ψ x| ≤ (H/r^2)*coarsePolynomialWeight r x) →
      ∀ (L : ℝ) (q : Fin n → ScreeningRadius),
      let μ := physicalScreeningProductLaw P L q
      let Z (p : Ω × (Fin n → UnitTorusCandidate)) :=
        ∑ u, physicalInitialTruncationCell φ W B strength ε ψ (unitCoarseGridSource N u) p.1
      let qRel := c*ε/r
      let w := coarseMeshWeight N r
      let v := qRel^4*(∑ u, (w u)^2)
      let D := C*H*(coupling strength ε)^2
      let cabs := 16*Real.exp 5
      let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*D*Real.sqrt (v*τ) +
        8*cabs*D*((3:ℝ)^6*qRel^2)*τ
      let M := (((2*b+1)^4 : ℕ) : ℝ)
      μ.real {p | M*a < |Z p|} ≤ 4*M*Real.exp (-τ) := by
  obtain ⟨C,hC,hMom⟩ := φ.exists_integral_physicalInitialTruncationCell_pow_le hB hc
  refine ⟨C+1,by positivity,?_⟩
  intro N n b hN₀ ε strength r H τ hε hε₁ hg hr hH hτ hClear hN hρr hColour ψ hψ L q μ Z qRel w v D cabs a M
  let UGrid := Fin 4 → Fin N
  let Pal := Fin ((2*b+1)^4)
  let ρ := c*ε
  have hρ : 0 < ρ := mul_pos hc hε
  have hD : 0 < D := by
    dsimp only [D,coupling]
    have hL : 0 < logCutoff ε := logCutoff_pos hε hε₁
    positivity
  let S := unitCoarseGridSource N
  let R (u : UGrid) := physicalInitialTruncationCell φ W B strength ε ψ (S u)
  have hR (u : UGrid) : Measurable (R u) := measurable_physicalInitialTruncationCell φ W B strength ε ψ (S u)
  have hMw (u : UGrid) : 0 < w u := by
    dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]
    positivity
  let k (u : UGrid) := qRel^2*w u
  have hk (u : UGrid) : 0 < k u := mul_pos (sq_pos_of_pos (div_pos hρ hr)) (hMw u)
  let X₀ (u : UGrid) (ω : Ω) := R u ω/k u
  let X (u : UGrid) (p : Ω × (Fin n → UnitTorusCandidate)) := X₀ u p.1
  have hX₀ (u : UGrid) : Measurable (X₀ u) := (hR u).div_const _
  have hMap : Measure.map (Prod.fst : Ω × (Fin n → UnitTorusCandidate) → Ω) μ = P := by
    simp [μ,physicalScreeningProductLaw]
  have hMP : MeasurePreserving (Prod.fst : Ω × (Fin n → UnitTorusCandidate) → Ω) μ P :=
    ⟨measurable_fst,hMap⟩
  obtain ⟨colour,hInd⟩ := exists_iIndepFun_physicalInitialTruncationCells_colour hN₀ b φ W
    B strength hε ψ hColour L q
  let J (j : Pal) := {u // colour u = j}
  have hXInd (j : Pal) : iIndepFun (fun u : J j ↦ X u.1) μ :=
    (hInd j).comp (fun u : J j ↦ fun x : ℝ ↦ x/k u.1) (fun _ ↦ measurable_id.div_const _)
  have hCell (u : UGrid) : (∫ p, X u p ∂μ) = 0 ∧ ∀ p : ℕ,
      Integrable (fun ω ↦ |X u ω|^p) μ ∧ (∫ ω, |X u ω|^p ∂μ) ≤ (D+D*(p : ℝ))^p := by
    have hVol : (volume : Measure UnitTorus).real (S u) ≤ ρ^4 := by
      have hSub := (unitCoarseGridSource_subset_ball hN₀ u).trans
        (Metric.closedBall_subset_closedBall (div_le_div_of_nonneg_right hN (by norm_num)))
      exact (measureReal_mono hSub).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using
        (unitTorus_measureReal_closedBall_le (unitCoarseGridCentre N u) (show 0 ≤ ρ/2 by positivity)))
    have hψ' (x : UnitTorus) (hx : x ∈ S u) : |ψ x| ≤ (H/r^2)*w u :=
      (hψ x).trans (mul_le_mul_of_nonneg_left
        (coarsePolynomialWeight_le_coarseMeshWeight hN₀ hr (hN.trans hρr) u hx) (by positivity))
    obtain ⟨hMean,hP⟩ := hMom W (strength := strength) hε hClear hr hH.le (hMw u).le ψ
      (S u) (measurableSet_unitCoarseGridSource _ _) hVol hψ'
    have hMapInt (F : Ω → ℝ) (hF : Measurable F) :
        (∫ p, F p.1 ∂μ) = ∫ p, F p ∂P := by
      rw [← hMap]
      exact (integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable).symm
    constructor
    · rw [show (∫ p, X u p ∂μ) = ∫ p, X₀ u p ∂P from hMapInt _ (hX₀ u)]
      simp only [X₀,integral_div,R,hMean,zero_div]
    intro p
    have hF (ω : Ω) : |X₀ u ω|^p = |R u ω|^p/(k u)^p := by
      change |R u ω/k u|^p = _
      rw [abs_div,abs_of_pos (hk u),div_pow]
    have hInt : Integrable (fun ω ↦ |X₀ u ω|^p) P := by
      simpa only [hF] using (hP p).1.div_const ((k u)^p)
    refine ⟨(hMP.integrable_comp hInt.aestronglyMeasurable).2 hInt,?_⟩
    rw [show (∫ ω, |X u ω|^p ∂μ) = ∫ ω, |X₀ u ω|^p ∂P from hMapInt _ ((hX₀ u).abs.pow_const _)]
    simp_rw [hF,integral_div]
    refine (div_le_div_of_nonneg_right (hP p).2 (pow_nonneg (hk u).le _)).trans ?_
    rw [← div_pow]
    have hw₀ := (hMw u).le
    have hk₀ := (hk u).le
    apply pow_le_pow_left₀ (by positivity)
    have hId : (C*H*qRel^2*w u*(coupling strength ε)^2*(p : ℝ))/k u =
        C*H*(coupling strength ε)^2*(p : ℝ) := by
      dsimp only [k]
      field_simp [show qRel ≠ 0 from (div_pos hρ hr).ne',(hMw u).ne'] <;> ring
    rw [hId]
    refine le_trans ?_ (le_add_of_nonneg_left hD.le)
    dsimp only [D]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hH.le) (sq_nonneg _)) (Nat.cast_nonneg _)
  let e : (Sigma J) ≃ UGrid :=
    { toFun := fun u ↦ u.2.1
      invFun := fun u ↦ ⟨colour u,⟨u,rfl⟩⟩
      left_inv := by rintro ⟨j,u,hu⟩; cases hu; rfl
      right_inv := fun _ ↦ rfl }
  have hV (j : Pal) : qRel^4*(∑ u : J j, (w u.1)^2) ≤ v := by
    classical
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ = ∑ u ∈ (Finset.univ : Finset (J j)).image Subtype.val, w u^2 := by
        rw [Finset.sum_image Subtype.val_injective.injOn]
      _ ≤ ∑ u : UGrid, w u^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hApprox : ∀ᵐ p ∂μ, |Z p-∑ j : Pal, ∑ u : J j,
      qRel^2*w u.1*(X u.1 p-∫ v, X u.1 v ∂μ)| ≤ 0 := by
    refine ae_of_all _ fun p ↦ ?_
    have hRel (u : UGrid) :
        qRel^2*w u*(X u p-∫ v, X u v ∂μ) = R u p.1 := by
      rw [(hCell u).1,sub_zero]
      change k u*(R u p.1/k u) = _
      exact mul_div_cancel₀ _ (hk u).ne'
    simp_rw [hRel]
    have h := Equiv.sum_comp e (fun u ↦ R u p.1)
    rw [Fintype.sum_sigma] at h
    change (∑ j : Pal, ∑ u : J j, R u.1 p.1) = ∑ u : UGrid, R u p.1 at h
    rw [h]
    change |Z p-Z p| ≤ 0
    simp
  simpa only [add_zero,Pal,Fintype.card_fin,M,a,cabs,qRel,ρ] using measure_nonlinearLocalApprox_abs_gt_le Z
    (fun j (u : J j) ↦ X u.1) (fun _ u ↦ (hX₀ u.1).comp measurable_fst) hXInd
    hD.le hD le_rfl (show 0 ≤ v by dsimp only [v]; positivity) (show 0 < (3:ℝ)^6 by positivity)
    (div_pos hρ hr) hτ (fun _ u p ↦ ((hCell u.1).2 p).1)
    (fun _ u p ↦ ((hCell u.1).2 p).2) (fun _ u ↦ w u.1)
    (fun _ u ↦ (abs_of_pos (hMw u.1)) ▸ coarseMeshWeight_le _ _ _) hV hApprox

end FixedMass
