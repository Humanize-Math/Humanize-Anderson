import Critical.AlarmMorreyKinetic
import Critical.AlarmMorreyKernel

/-! Local mass contraction for the matrix kinetic energy plus a multiplication
potential and a screened kernel. The last error is proportional to the
accumulated second moment, which vanishes for each fixed dyadic step. -/
noncomputable section
namespace Critical.Shield.Alarm.Morrey
open FixedMass PAM4D MeasureTheory Modes Set Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

abbrev DomainOp := UnitTorusDomain →ₗ[ℂ] UnitTorusL2

def Decomposed (A : DomainOp) (E : ℝ) : Prop :=
  ∃ (G : KineticMatrix) (hG : matrixCube G (1/8)) (V T : UnitTorusOperator),
    (∀ χ u, V (torusMultiplication χ u) = torusMultiplication χ (V u)) ∧
    HasMoment T E ∧ (∀ u v, ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ) ∧
    ∀ u, A u = (matrixKinetic G hG).D u + V (u:UnitTorusL2) + T (u:UnitTorusL2)

def LocalGap (A : DomainOp) (r c : ℝ) : Prop :=
  ∀ (z : UnitTorus) (u : UnitTorusDomain), (∀ᵐ x ∂(volume : Measure UnitTorus),
    x ∉ unitGaugeCube z r 4 → (u:UnitTorusL2) x = 0) →
      c * r⁻¹^2 * ‖(u:UnitTorusL2)‖^2 ≤ (⟪(u:UnitTorusL2),A u⟫_ℂ).re

private theorem cutoff_bound {A : DomainOp} {E : ℝ} (h : Decomposed A E)
    (χ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x ↦ χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x) (hCap : ∀ x, ‖χ x‖ ≤ 1)
    (d : C(UnitTorus, ℝ)) (hd : ∀ x, d x ∈ Icc 0 1) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hJet : ∀ j x, ‖unitCutoffJet χ j 1 x‖ ≤ K * Real.sqrt (d x))
    (u : UnitTorusDomain)
    (hLocalGap : let v := unitDomainCutoff χ hχ u
      c * ‖(v : UnitTorusL2)‖ ^ 2 ≤ (⟪(v : UnitTorusL2),A v⟫_ℂ).re) :
    c / 2 * ‖torusMultiplication χ (u : UnitTorusL2)‖ ^ 2 ≤
      6 * K ^ 2 * ‖dampingSquareRoot d (u : UnitTorusL2)‖ ^ 2 +
        (‖A u‖ ^ 2 / (2 * c) + 8*K^2*E*‖(u:UnitTorusL2)‖^2) := by
  let M := torusMultiplication χ
  let v := unitDomainCutoff χ hχ u
  have he : (v:UnitTorusL2) = M (u:UnitTorusL2) := rfl
  have hErr : (⟪A v,(v:UnitTorusL2)⟫_ℂ).re - (⟪M (A u),(v:UnitTorusL2)⟫_ℂ).re ≤
      6*K^2*‖dampingSquareRoot d (u:UnitTorusL2)‖^2 + 8*K^2*E*‖(u:UnitTorusL2)‖^2 := by
    obtain ⟨G,hG,V,T,hV,hT,ht,hA⟩ := h
    have hk := kinetic hG hχ hReal d hJet u
    have hl := kernel hT ht hχ hReal hK (fun i x =>
      (hJet i x).trans (mul_le_of_le_one_right hK (Real.sqrt_le_one.mpr (hd x).2))) (u:UnitTorusL2)
    dsimp only at hk hl
    have hVe : V (v:UnitTorusL2) = M (V (u:UnitTorusL2)) := hV χ _
    rw [hA,hA,hVe]
    simp only [map_add,inner_add_left,Complex.add_re]
    convert add_le_add hk hl using 1
    change _ = (⟪(matrixKinetic G hG).D v,(v:UnitTorusL2)⟫_ℂ).re -
      (⟪M ((matrixKinetic G hG).D u),(v:UnitTorusL2)⟫_ℂ).re +
      ((⟪T (v:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ).re - (⟪M (T (u:UnitTorusL2)),(v:UnitTorusL2)⟫_ℂ).re)
    ring
  have hMf : ‖M (A u)‖ ≤ ‖A u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [torusMultiplication_coe χ (A u)] with x hx
    rw [hx, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hCap x)
  have hF : (⟪M (A u),(v:UnitTorusL2)⟫_ℂ).re ≤ ‖A u‖ * ‖(v:UnitTorusL2)‖ :=
    (re_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_right hMf (norm_nonneg _))
  have hYoung : ‖A u‖ * ‖(v:UnitTorusL2)‖ - c / 2 * ‖(v:UnitTorusL2)‖ ^ 2 ≤ ‖A u‖ ^ 2 / (2*c) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg (c * ‖(v:UnitTorusL2)‖ - ‖A u‖)]
  change c * ‖(v:UnitTorusL2)‖ ^ 2 ≤ (⟪(v:UnitTorusL2), A v⟫_ℂ).re at hLocalGap
  rw [← inner_conj_symm, Complex.conj_re] at hLocalGap
  change c / 2 * ‖M (u:UnitTorusL2)‖ ^ 2 ≤ _
  rw [← he]
  linarith only [hLocalGap,hErr,hF,hYoung]

private theorem torusLocalMass_union_diff {A B : Set UnitTorus} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (u : UnitTorusL2) :
    torusLocalMass A u + torusLocalMass (B \ A) u = torusLocalMass B u := by
  let F (x : UnitTorus) := ‖u x‖ ^ 2
  have hI : Integrable F := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have hC : MeasurableSet (B \ A) := hB.diff hA
  simp only [torusLocalMass, ← integral_indicator hA, ← integral_indicator hB, ← integral_indicator hC]
  rw [← integral_add (hI.indicator hA) (hI.indicator hC)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [F, hx, hAB hx]
  · by_cases hy : x ∈ B <;> simp [F, hx, hy]

theorem contraction : ∃ J : ℝ, 0 ≤ J ∧ ∀ {A : DomainOp} {E r c : ℝ},
    Decomposed A E → 0 < r → 0 < c → LocalGap A r c →
    ∀ (z : UnitTorus) (u : UnitTorusDomain),
      torusLocalMass (unitGaugeCube z r 1) (u:UnitTorusL2) ≤
        (6 * J ^ 2) / (c/2 + 6*J^2) * torusLocalMass (unitGaugeCube z (2*r) 1) (u:UnitTorusL2) +
        (r^4 * ‖A u‖^2 / (2*c) + 8*J^2*E*‖(u:UnitTorusL2)‖^2)/(c/2 + 6*J^2) := by
  obtain ⟨J,hJ,hCut⟩ := exists_morrey_cutoff
  refine ⟨J,hJ,?_⟩
  intro F E r c hF hr hc hGap z u
  obtain ⟨χ,d,hχ,hReal,hCap,hCore,hOut,hd,hdOut,hJet⟩ := hCut z hr
  let A := unitGaugeCube z r 1
  let B := unitGaugeCube z r 4
  let v : UnitTorusL2 := u
  let M := torusMultiplication χ
  let C := dampingSquareRoot d
  have hA : MeasurableSet A := measurableSet_unitGaugeCube z r 1
  have hB : MeasurableSet B := measurableSet_unitGaugeCube z r 4
  have hAB : A ⊆ B := fun x hx j ↦ (hx j).trans (by norm_num)
  have hχMass : torusLocalMass A v ≤ ‖M v‖ ^ 2 := by
    rw [torusLocalMass, ← integral_indicator hA, ← complexL2_integral_norm_sq]
    have hF := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
    have hG := (Lp.memLp (M v)).integrable_norm_pow (p := 2) (by decide)
    refine integral_mono_ae (hF.indicator hA) hG ?_
    filter_upwards [torusMultiplication_coe χ v] with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, hx, hCore x h, one_mul]
    · rw [indicator_of_not_mem h]
      exact sq_nonneg _
  have hdMass : ‖C v‖ ^ 2 ≤ torusLocalMass (B \ A) v := by
    rw [torusLocalMass, ← integral_indicator (hB.diff hA), ← complexL2_integral_norm_sq]
    have hF := (Lp.memLp (C v)).integrable_norm_pow (p := 2) (by decide)
    have hG := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
    refine integral_mono_ae hF (hG.indicator (hB.diff hA)) ?_
    filter_upwards [dampingSquareRoot_coe d v] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hd x).1]
    by_cases h : x ∈ B \ A
    · rw [indicator_of_mem h]
      exact mul_le_of_le_one_left (sq_nonneg _) (hd x).2
    · rw [indicator_of_not_mem h, hdOut x h, zero_mul]
  have hLoc : c * r⁻¹ ^ 2 * ‖(unitDomainCutoff χ hχ u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(unitDomainCutoff χ hχ u : UnitTorusL2),
        F (unitDomainCutoff χ hχ u)⟫_ℂ).re := by
    apply hGap z
    rw [unitDomainCutoff_coe]
    filter_upwards [torusMultiplication_coe χ v] with x hx h
    change (M v) x = 0
    rw [hx, hOut x h, zero_mul]
  have hStep := cutoff_bound hF χ hχ hReal hCap d hd
    (mul_pos hc (sq_pos_of_pos (inv_pos.mpr hr))) (div_nonneg hJ hr.le) hJet u hLoc
  have h := (mul_le_mul_of_nonneg_left hχMass (by positivity : 0 ≤ c * r⁻¹ ^ 2 / 2)).trans
    (hStep.trans (add_le_add (mul_le_mul_of_nonneg_left hdMass (by positivity)) le_rfl))
  have hn := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have hScalar : (c / 2) * torusLocalMass A v ≤ 6 * J ^ 2 * torusLocalMass (B \ A) v +
      (r ^ 4 * ‖F u‖ ^ 2 / (2 * c) + 8*J^2*E*‖(u:UnitTorusL2)‖^2) := by
    convert hn using 1 <;> field_simp [hr.ne', hc.ne'] <;> ring
  have hFinal := local_mass_decay_step (by positivity : 0 < c / 2) (by positivity : 0 ≤ 6 * J ^ 2)
    (torusLocalMass_union_diff hA hB hAB v) hScalar
  rwa [show B = unitGaugeCube z (2 * r) 1 from unitGaugeCube_double_radius z r] at hFinal

end Critical.Shield.Alarm.Morrey

