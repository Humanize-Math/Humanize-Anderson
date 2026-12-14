import FixedMass.PhysicalCoreStripMGF
import FixedMass.PhysicalCoarseMeshAmplitude
import FixedMass.PhysicalCoarseMeshStripVariance

/-! Closing the finite coarse MGF on the literal equal mesh. The
scale inequalities specify the two little heat-time and box lengths
and apply to any admissible period. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem variance_strip_source_disjoint_sum_eq {Ω I : Type*} [Fintype I] [MeasurableSpace Ω]
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (ψ : C(UnitTorus × UnitTorus, ℝ))
    (S : I → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i)) (hSD : Pairwise (Disjoint on S)) :
    (fun p ↦ ∑ i, physicalFullKernelCellPairing ht V ψ (S i) p) =
      physicalFullKernelCellPairing ht V ψ (⋃ i, S i) :=
  funext (sum_physicalFullKernelCellPairing_union ht V ψ S hS hSD)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_log_mgf_physical_coarse_mesh_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {mass δ α : ℝ} (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ B₁ B₂ γ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < γ ∧
      ∀ {J n m s : ℕ} (hn : 0 < n) (hm : 0 < m) (hs : 2*s ≤ m)
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r ρ R M b A : ℝ} [Fact (0 < (1 : ℝ)/r)]
      (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ) (hM : 0 ≤ M) (hA : 0 ≤ A),
      ρ ≤ r → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ ≤ R/(32*Real.pi) → 0 ≤ b → ρ/2+b*ρ ≤ R/(32*Real.pi) →
      ρ/2 ≤ 1/((n*m : ℕ) : ℝ) → 1/((n*m : ℕ) : ℝ) ≤ ρ → 1/(n : ℝ) ≤ r →
      0 ≤ M+ε*φ.radius → M+ε*φ.radius ≤ (s : ℝ)/((n*m : ℕ) : ℝ) →
      M+ε*φ.radius ≤ 1/(n : ℝ) →
      ∀ (strength C L : ℝ) (q : Fin J → ScreeningRadius), R+screeningScheduleInputReach q ≤ M →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct mass hMass
        (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt mass hMass hρ δ (U.operator p)) →
      ∀ ψ : C(UnitTorus × UnitTorus, ℝ),
      (∀ x y, ‖ψ (x,y)‖ ≤ (A/r^2)*coarsePolynomialWeight r x) → ‖ψ‖ ≤ A/r^2 →
      let V := fun p ↦ effectivePotential (cutoffGreen mass (ρ^2) hMass (pow_pos hρ 2)) (U.operator p)
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Cov := physicalRelativeCumulant μ ht (fun _ ↦ V) coarseCovarianceOrder
      ∀ {D : ℝ}, 0 ≤ D → (∀ z, ‖Cov z‖ ≤ D) →
      let Z := centeredKernelStatistic μ (physicalFullKernelCellPairing ht V ψ univ)
      let d := B₁*A*(r/ρ)^2*(Real.exp (-γ*b)+(2*b)^4*Real.exp (-γ*(R/ρ)))
      let Mbox := B₀*A*(ρ/r)^2*(2*b)^4*(m : ℝ)^4
      let Gstrip := B₂*A^2*((s : ℝ)/(m : ℝ))*∫ z, uvScaledExteriorWeight ρ 8 z * ‖Cov z‖
      let Svar := 2*Gstrip+2*d^2
      ∃ Vcore : ℝ, 0 ≤ Vcore ∧ 0 ≤ d ∧ 0 ≤ Svar ∧
        |Real.sqrt (variance Z μ) - Real.sqrt Vcore| ≤ Real.sqrt Svar+d ∧
        ∀ (u : ℝ) {h η : ℝ}, 2 < h →
        |(1-2/h)⁻¹*u| * Mbox ≤ η → |((Fintype.card CoarseColour : ℝ)*(h*u))| * Mbox ≤ η →
        |h*u| * d ≤ η →
        Real.log (mgf Z μ u) ≤ u^2/2*Real.exp η *
          ((1-2/h)⁻¹*Vcore+((Fintype.card CoarseColour : ℝ)*h)*Svar+h*d^2) := by
  obtain ⟨Cbox,γ,hCbox,hγ,hMGF⟩ := exists_log_mgf_physical_coarse_core_strip_and_moments_le
    (P := P) hMass hδ hα
  obtain ⟨Ctotal,hCtotal,hTotal⟩ := exists_sum_physicalCoarseMeshPairWeight_le
  obtain ⟨Cstrip,hCstrip,hStrip⟩ := exists_variance_physicalCoarseMeshStrip_union_and_sum_le
  refine ⟨2*(3:ℝ)^6*Cbox,2*Ctotal*Cbox,Cstrip,γ,by positivity,by positivity,hCstrip,hγ,?_⟩
  intro J n m s hn hm hs φ W B ε r ρ R M b A _ hB hε hr hρ hM hA hρr hρ₁ hπρ hTime hRadius hb hBoth
    hLow hN hBox hReach₀ hReach₁ hReach₂ strength C L q hReach μ U hGap ψ hψ hψn V ht Cov D hD hCov
    Z d Mbox Gstrip Svar
  let w := physicalCoarseMeshPairWeight (n*m) r A
  have hw : ∀ k, 0 ≤ w k := physicalCoarseMeshPairWeight_nonneg _ _ hA
  have hwψ := physicalCoarseMeshPairWeight_test_le (Nat.mul_pos hn hm) hr hρr hN hA ψ hψ
  obtain ⟨c,hDis,hCover,hCoreSep,hStripSep⟩ := exists_unitCoarseCoreStripCells hn hm hN φ
    hReach₀ hReach₁ hReach₂ ψ w hw hwψ
  let idx := coarseCoreStripGridIndex c m s
  let G := CoarseCoreStripBoxes c
  let K := CoarseCoreStripCells (c := c) m s
  let cell (j : G) (i : K j) := unitCoarseCell (Nat.mul_pos hn hm) hN ψ (idx ⟨j,i⟩) (w (idx ⟨j,i⟩)) (hw _) (hwψ _)
  let Y (j : Sigma (CoarseColouredBoxes c)) (p : Ω × (Fin J → UnitTorusCandidate)) :=
    ∑ i, physicalFullKernelCellPairing ht V ψ (cell (.inr j) i).source p
  let appr (j : G) (p : Ω × (Fin J → UnitTorusCandidate)) :=
    ∑ i, (cell j i).regionalValue hM φ W hMass hB hε hα hρ strength C L q b p
  let T (p : Ω × (Fin J → UnitTorusCandidate)) :=
    ∑ j : CoarseBoxIndex n, centeredKernelStatistic μ (appr (.inl j)) p
  let S (p : Ω × (Fin J → UnitTorusCandidate)) :=
    ∑ j : Sigma (CoarseColouredBoxes c), centeredKernelStatistic μ (appr (.inr j)) p
  let moment := ∑ j : CoarseColour, ∑ k : CoarseColouredBoxes c j,
    ∫ p, (centeredKernelStatistic μ (appr (.inr ⟨j,k⟩)) p)^2 ∂μ
  let aBox (j : G) := ∑ i, (cell j i).weight * Cbox * (2*b)^4 * ρ^2
  let uexp := Real.exp (-γ*b)+(2*b)^4*Real.exp (-γ*(R/ρ))
  let err (j : G) := ∑ i, (cell j i).weight * Cbox * ρ^2 * uexp
  let d₀ := 2*((∑ j : CoarseBoxIndex n, err (.inl j))+
    (∑ k : CoarseColour, ∑ j : CoarseColouredBoxes c k, err (.inr ⟨k,j⟩)))
  have hPhysical := hMGF φ W hB hε hρ hM hρ₁ hπρ hTime hRadius hb hBoth strength C L q hReach hGap
    (I := CoarseBoxIndex n) (C := CoarseColour) (J := CoarseColouredBoxes c) ψ K cell hDis hCover hCoreSep hStripSep
  have hAmp (j : G) : 2*aBox j ≤ Mbox := by
    dsimp only [aBox,Mbox,cell,unitCoarseCell]
    simp only [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sum_coarseCoreStripCells_physicalCoarseMeshPairWeight_le hA c j) hCbox) (by positivity)) (by positivity))
      (by norm_num)).trans_eq (by field_simp [hr.ne']; ring)
  have hd₀₀ : 0 ≤ d₀ := by
    have hErr (j : G) : 0 ≤ err j := Finset.sum_nonneg fun i _ ↦ by
      have h := (cell j i).weight_nonneg
      dsimp only [uexp]
      positivity
    exact mul_nonneg (by norm_num) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ hErr _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hErr _))
  have hd₀ : d₀ ≤ d := by
    have htSum := hTotal (Nat.mul_pos hn hm) hr hρ hρr hA hLow hN
    have hSum : (∑ j : G, ∑ i : K j, w (idx ⟨j,i⟩)) = ∑ u, w u :=
      sum_coarseCoreStripCells_physicalCoarseMeshPairWeight_eq r A c
    rw [Fintype.sum_sum_type,Fintype.sum_sigma] at hSum
    dsimp only [d₀,err,cell,unitCoarseCell]
    simp only [← Finset.sum_mul,← add_mul,hSum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htSum hCbox) (by positivity))
      (by dsimp only [uexp]; positivity)) (by norm_num)).trans_eq
        (by dsimp only [d,uexp]; field_simp [hρ.ne']; ring)
  have hψStrip (x : UnitTorus) (z : Fin 3 → UnitTorus) :
      ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤ (A^2/r^4)*coarsePolynomialWeight r x := by
    have hx := coarsePolynomialWeight_nonneg (r := r) x
    exact (mul_le_mul (hψ x (x+z 0)) ((ψ.norm_coe_le_norm _).trans hψn) (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [hr.ne']; ring)
  have hStripRaw := hStrip hn hm hs hr hρ hMass hδ hα hB hε (sq_nonneg A) hρ₁ hπρ hTime hBox (hN.trans hρr)
    φ W strength C L q ψ hψStrip hGap hD hCov
  let e : (Sigma (CoarseColouredBoxes c)) ≃ CoarseBoxIndex n :=
    { toFun := fun j ↦ j.2.1
      invFun := fun j ↦ ⟨c j,⟨j,rfl⟩⟩
      left_inv := by rintro ⟨j,k,hk⟩; cases hk; rfl
      right_inv := fun _ ↦ rfl }
  have hY (j : Sigma (CoarseColouredBoxes c)) :
      Y j = physicalFullKernelCellPairing ht V ψ (physicalCoarseStripSource (m := m) (s := s) (e j)) := by
    rcases j with ⟨j,k,hk⟩
    apply variance_strip_source_disjoint_sum_eq
    · exact fun i ↦ measurableSet_unitCoarseGridSource _ _
    · intro i i' hi
      apply (unitCoarseGrid_partition (Nat.mul_pos hn hm)).1
      intro he
      exact hi (Subtype.ext (congrArg Prod.snd ((unitCoarseBoxCellEquiv n m).injective he)))
  have hYSum : (fun p ↦ ∑ j : Sigma (CoarseColouredBoxes c), Y j p) =
      fun p ↦ ∑ l : CoarseBoxIndex n, physicalFullKernelCellPairing ht V ψ
        (physicalCoarseStripSource (m := m) (s := s) l) p := by
    funext p
    let F (k : CoarseBoxIndex n) :=
      physicalFullKernelCellPairing ht V ψ (physicalCoarseStripSource (m := m) (s := s) k) p
    calc
      _ = ∑ j : Sigma (CoarseColouredBoxes c), F (e j) :=
        Finset.sum_congr rfl fun j _ ↦ congrFun (hY j) p
      _ = ∑ k : CoarseBoxIndex n, F k := Equiv.sum_comp e F
  have hYVar : (∑ j : Sigma (CoarseColouredBoxes c), variance (Y j) μ) =
      ∑ l : CoarseBoxIndex n, variance (physicalFullKernelCellPairing ht V ψ
        (physicalCoarseStripSource (m := m) (s := s) l)) μ := by
    let F (k : CoarseBoxIndex n) :=
      variance (physicalFullKernelCellPairing ht V ψ (physicalCoarseStripSource (m := m) (s := s) k)) μ
    calc
      _ = ∑ j : Sigma (CoarseColouredBoxes c), F (e j) :=
        Finset.sum_congr rfl fun j _ ↦ congrArg (fun f ↦ variance f μ) (hY j)
      _ = ∑ k : CoarseBoxIndex n, F k := Equiv.sum_comp e F
  have h₀ : 0 ≤ d := hd₀₀.trans hd₀
  have hErrVar := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀₀ hd₀ 2) (by norm_num : (0 : ℝ) ≤ 2)
  have hRV : variance (fun p ↦ ∑ j : Sigma (CoarseColouredBoxes c), Y j p) μ ≤ Gstrip := by
    rw [hYSum]
    exact hStripRaw.1
  have hRM : (∑ j : Sigma (CoarseColouredBoxes c), variance (Y j) μ) ≤ Gstrip := by
    rw [hYVar]
    exact hStripRaw.2
  have hStripV : variance S μ ≤ Svar := by
    have hV : variance S μ ≤ 2*variance (fun p ↦ ∑ j : Sigma (CoarseColouredBoxes c), Y j p) μ + 2*d₀^2 :=
      hPhysical.2.1
    exact hV.trans (add_le_add (mul_le_mul_of_nonneg_left hRV (by norm_num)) hErrVar)
  have hStripM : moment ≤ Svar := by
    have hM : moment ≤ 2*(∑ j : Sigma (CoarseColouredBoxes c), variance (Y j) μ)+2*d₀^2 :=
      hPhysical.2.2.1
    exact hM.trans (add_le_add (mul_le_mul_of_nonneg_left hRM (by norm_num)) hErrVar)
  refine ⟨variance T μ,variance_nonneg _ _,h₀,(variance_nonneg _ _).trans hStripV,
    hPhysical.1.trans (add_le_add (Real.sqrt_le_sqrt hStripV) hd₀),?_⟩
  intro u h η hh hx hy he
  have h1 := hPhysical.2.2.2 u hh
    (fun i ↦ (mul_le_mul_of_nonneg_left (hAmp (.inl i)) (abs_nonneg _)).trans hx)
    (fun k j ↦ (mul_le_mul_of_nonneg_left (hAmp (.inr ⟨k,j⟩)) (abs_nonneg _)).trans hy)
    ((mul_le_mul_of_nonneg_left hd₀ (abs_nonneg _)).trans he)
  have hH₀ : 0 ≤ h := (zero_lt_two.trans hh).le
  have hMoment : ((Fintype.card CoarseColour : ℝ)*h)*moment ≤ ((Fintype.card CoarseColour : ℝ)*h)*Svar :=
    mul_le_mul_of_nonneg_left hStripM (mul_nonneg (Nat.cast_nonneg _) hH₀)
  have hErr : h*d₀^2 ≤ h*d^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀₀ hd₀ 2) hH₀
  have hFinite : Real.log (mgf Z μ u) ≤ u^2/2*Real.exp η *
      ((1-2/h)⁻¹*variance T μ+((Fintype.card CoarseColour : ℝ)*h)*moment+h*d₀^2) := h1
  exact hFinite.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left hMoment ((1-2/h)⁻¹*variance T μ)) hErr)
    (mul_nonneg (div_nonneg (sq_nonneg u) (by norm_num)) (Real.exp_nonneg η)))

end FixedMass
