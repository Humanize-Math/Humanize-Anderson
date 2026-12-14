import FixedMass.RareRoughKernelWeightLimit
import FixedMass.RareRayleighLimitPairings
import FixedMass.RareRayleighRescaledSquare
import FixedMass.PhysicalHeatKernelSpatialDecay

/-! Weighted estimates for the actual screened inverse pass to its
Euclidean weak limit on exponentially localized L² sources. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem norm_rare_weighted_unscaled_restriction_le (L : ℝ) [Fact (0 < L)]
    {r κ C a : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hRate : 2*Real.pi*κ/(L*r) ≤ a) (x : Coordinates 4) (f h : EuclideanRealL2)
    (hf : ∀ᵐ z ∂(volume : Measure (Coordinates 4)), ‖f z‖ ≤ C*Real.exp (-a*dist z x)*‖h z‖) :
    let X := torusProjection4 1 (L⁻¹ • x)
    let W := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight X r κ))
    ‖W ((rareTorusRescaling L).symm (rareCenteredComplexRestriction L f))‖ ≤ C*Real.exp κ*‖h‖ := by
  intro X W
  have hL : 0 < L := Fact.out
  let g := (rareTorusRescaling L).symm (rareCenteredComplexRestriction L f)
  let k := (rareTorusRescaling L).symm (rareCenteredComplexRestriction L h)
  have hk : ‖k‖ ≤ ‖h‖ := by
    rw [show ‖k‖ = ‖rareCenteredComplexRestriction L h‖ from (rareTorusRescaling L).symm.norm_map _]
    rw [← rareCenteredComplexRestrictionCLM_apply]
    refine ((rareCenteredComplexRestrictionCLM L).le_opNorm h).trans ?_
    have hB := mul_le_mul_of_nonneg_right (rareCenteredComplexRestrictionCLM_norm_le L) (norm_nonneg h)
    simpa only [one_mul] using hB
  refine (show ‖W g‖ ≤ C*Real.exp κ*‖k‖ from ?_).trans
    (mul_le_mul_of_nonneg_left hk (mul_nonneg hC (Real.exp_nonneg _)))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let P := rareCenteredRepresentative L
  let D := rareTorusDilation L
  let H := {z : UnitTorus | ‖W g z‖ ≤ C*Real.exp κ*‖k z‖}
  have hH : MeasurableSet H := measurableSet_le
    ((Lp.stronglyMeasurable (W g)).norm.measurable)
    ((Lp.stronglyMeasurable k).norm.measurable.const_mul _)
  have hMP := rareTorusDilation_measurePreserving L
  change ∀ᵐ z ∂(volume : Measure UnitTorus), z ∈ H
  apply (Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr (pow_pos hL 4)).ne').1
  rw [← hMP.map_eq,ae_map_iff (p := fun y : UnitTorus ↦ y ∈ H) hMP.measurable.aemeasurable hH]
  have hP := rareCenteredRepresentative_measurePreserving L
  have hP' : Measure.QuasiMeasurePreserving P (volume : Measure (PAMTorus L))
      (volume : Measure (Coordinates 4)) := by
    refine ⟨hP.measurable,?_⟩
    rw [hP.map_eq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hFg := rareTorusRescaling_coe L g
  have hFk := rareTorusRescaling_coe L k
  dsimp only [g,k] at hFg hFk
  rw [LinearIsometryEquiv.apply_symm_apply] at hFg hFk
  have hW : ∀ᵐ z ∂(volume : Measure (PAMTorus L)),
      W g (D z) = (Real.exp (screeningDistanceWeight X r κ (D z)) : ℂ)*g (D z) := by
    have h := (Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr (pow_pos hL 4)).ne').2
      (torusMultiplication_coe (unitTorusExponentialWeight (screeningDistanceWeight X r κ)) g)
    exact hMP.quasiMeasurePreserving.ae h
  filter_upwards [hP'.ae hf,rareCenteredComplexRestriction_coe L f,
    rareCenteredComplexRestriction_coe L h,hFg,hFk,hW] with z hfz hRf hRh hg hk hWz
  have hScale : dist (D z) X ≤ L⁻¹*dist (P z) x := by
    dsimp only [X,P,D]
    have he : rareTorusDilation L z = torusProjection4 1 (L⁻¹ • rareCenteredRepresentative L z) := by
      calc
        _ = rareTorusDilation L (torusProjection4 L (rareCenteredRepresentative L z)) := by
          rw [torusProjection4_rareCenteredRepresentative]
        _ = _ := rareTorusDilation_projection L _
    rw [he]
    have hz : dist (torusProjection4 1 (L⁻¹ • rareCenteredRepresentative L z))
        (torusProjection4 1 (L⁻¹ • x)) ≤ L⁻¹*dist (rareCenteredRepresentative L z) x := by
      refine (unitTorusProjection_dist_le_inf_norm _ _).trans_eq ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le),dist_eq_norm]
    simpa only [torusProjection4_rareCenteredRepresentative] using hz
  have hExponent : screeningDistanceWeight X r κ (D z) ≤ κ+a*dist (P z) x := by
    refine (screeningDistanceWeight_bounds X (D z) hr hr₁ hκ).2.trans ?_
    have h := mul_le_mul_of_nonneg_left hScale (show 0 ≤ κ/r*(2*Real.pi) by positivity)
    have he : κ/r*(r+2*Real.pi*dist (D z) X) =
        κ+(κ/r*(2*Real.pi))*dist (D z) X := by field_simp [hr.ne'] <;> ring
    rw [he]
    have he' : (κ/r*(2*Real.pi))*(L⁻¹*dist (P z) x) =
        (2*Real.pi*κ/(L*r))*dist (P z) x := by field_simp [hr.ne',hL.ne'] <;> ring
    rw [he'] at h
    exact add_le_add_left (h.trans (mul_le_mul_of_nonneg_right hRate dist_nonneg)) _
  have hReal : Real.exp (screeningDistanceWeight X r κ (D z))*‖f (P z)‖ ≤ C*Real.exp κ*‖h (P z)‖ := by
    refine (mul_le_mul_of_nonneg_left hfz (Real.exp_nonneg _)).trans ?_
    have he : Real.exp (screeningDistanceWeight X r κ (D z))*Real.exp (-a*dist (P z) x) ≤ Real.exp κ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hExponent]
    calc
      _ = C*(Real.exp (screeningDistanceWeight X r κ (D z))*Real.exp (-a*dist (P z) x))*‖h (P z)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC) (norm_nonneg _)
  have hg' := congrArg norm (hg.symm.trans hRf)
  have hk' := congrArg norm (hk.symm.trans hRh)
  change ‖((L⁻¹ ^ 2 : ℝ) : ℂ)*g (D z)‖ = ‖(f (P z) : ℂ)‖ at hg'
  change ‖((L⁻¹ ^ 2 : ℝ) : ℂ)*k (D z)‖ = ‖(h (P z) : ℂ)‖ at hk'
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg L⁻¹)] at hg' hk'
  change ‖W g (D z)‖ ≤ C*Real.exp κ*‖k (D z)‖
  rw [hWz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hL))
  calc
    _ = Real.exp (screeningDistanceWeight X r κ (D z))*‖f (P z)‖ := by rw [mul_left_comm,hg']
    _ ≤ _ := hReal
    _ = _ := by rw [mul_left_comm (L⁻¹^2),hk']

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 3000 in
theorem exists_rareCenteredScreenedInverse_localizedPair_bound {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C γ a : ℝ, 0 ≤ C ∧ 0 < γ ∧ 0 < a ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (L r : ℕ → ℝ)
      (hL₀ : ∀ n, Fact (0 < L n)) (hr : ∀ n, 0 < r n),
      Tendsto L atTop atTop → Tendsto r atTop (𝓝 0) →
      Tendsto (fun n ↦ L n*r n) atTop (𝓝 1) →
      ∀ (U : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω),
      (∀ᶠ n in atTop, physicalScreeningGapAt m hm (hr n) δ ((U n).operator (ω n))) →
      let S (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
        (@rareScaledScreenedInverse (L n) m ((r n)^2) (hL₀ n) hm (pow_pos (hr n) 2) ((U n).operator (ω n)))
      ∀ T : EuclideanRealL2 →L[ℝ] EuclideanRealL2,
      (∀ f g, Tendsto (fun n ↦ ⟪f,S n g⟫_ℝ) atTop (𝓝 ⟪f,T g⟫_ℝ)) →
      ∀ (x y : Coordinates 4) (f g h k : EuclideanRealL2) {F G : ℝ}, 0 ≤ F → 0 ≤ G →
      (∀ᵐ z ∂(volume : Measure (Coordinates 4)), ‖f z‖ ≤ F*Real.exp (-a*dist z x)*‖h z‖) →
      (∀ᵐ z ∂(volume : Measure (Coordinates 4)), ‖g z‖ ≤ G*Real.exp (-a*dist z y)*‖k z‖) →
      |⟪f,T g⟫_ℝ| ≤ C*F*G*Real.exp (-γ*dist x y)*‖h‖*‖k‖ := by
  obtain ⟨κ,hκ,hWeight⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ one_pos
  let a := 4*Real.pi*κ
  let γ := κ/3
  let C := (8/δ)*Real.exp κ*Real.exp κ
  refine ⟨C,γ,a,by dsimp only [C]; positivity,by dsimp only [γ]; positivity,by dsimp only [a]; positivity,?_⟩
  intro Ω _ L r hL₀ hr hL hr₀ hLen U ω hGap S T hT x y f g h k F G hF hG hf hg
  have hLSub : ∀ᶠ n in atTop, (L n)⁻¹*dist x y < 1/2 := by
    have h := (tendsto_inv_atTop_zero.comp hL).mul_const (dist x y)
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds (by norm_num))
  have hπ := hr₀.const_mul (2*Real.pi)
  rw [mul_zero] at hπ
  apply le_of_tendsto ((hT f g).abs)
  filter_upwards [hGap,hLSub,hr₀.eventually (Iio_mem_nhds zero_lt_one),
    hπ.eventually (Iio_mem_nhds zero_lt_one),
    hLen.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hLen.eventually (Iio_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hn hTiny hSmall hSmallπ hLo hHi
  let l := L n
  letI : Fact (0 < l) := hL₀ n
  have hl : 0 < l := Fact.out
  let J := rareTorusRescaling l
  let u := J.symm (rareCenteredComplexRestriction l f)
  let v := J.symm (rareCenteredComplexRestriction l g)
  let X := torusProjection4 1 (l⁻¹ • x)
  let Y := torusProjection4 1 (l⁻¹ • y)
  let R := screenedInverse m ((r n)^2) hm (pow_pos (hr n) 2) ((U n).operator (ω n))
  let Xw := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight X (r n) κ))
  let Yw := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight Y (r n) κ))
  have hRate : 2*Real.pi*κ/(l*r n) ≤ a := by
    apply (div_le_iff₀ (mul_pos hl (hr n))).2
    exact (le_of_eq (show 2*Real.pi*κ = a*(1/2) by dsimp only [a]; ring)).trans
      (mul_le_mul_of_nonneg_left hLo.le (by dsimp only [a]; positivity))
  have hU : ‖Xw u‖ ≤ F*Real.exp κ*‖h‖ :=
    norm_rare_weighted_unscaled_restriction_le l (hr n) hSmall.le hκ.le hF hRate x f h hf
  have hV : ‖Yw v‖ ≤ G*Real.exp κ*‖k‖ :=
    norm_rare_weighted_unscaled_restriction_le l (hr n) hSmall.le hκ.le hG hRate y g k hg
  have hW : ‖Yw (R v)‖ ≤ (2/δ)*(r n)^2*‖Yw v‖ := by
    exact (hWeight (hr n) hSmall.le hSmallπ.le (U n) (ω n) hn Y).2 v
  have hDist : dist X Y = l⁻¹*dist x y := by
    have he := dist_rareRoughCellProjection_eq (inv_pos.mpr hl).le 0 x y hTiny
    simpa only [X,Y,rareRoughCellProjection,zero_add] using he
  have hExp : Real.exp (-(κ/r n)*(2*dist X Y/3)) ≤ Real.exp (-γ*dist x y) := by
    rw [hDist]
    apply Real.exp_le_exp.mpr
    have h : γ ≤ (2*κ)/(3*(l*r n)) := by
      apply (le_div_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left hHi.le (show 0 ≤ κ by exact hκ.le)
      dsimp only [γ]
      nlinarith only [h]
    have hPos : γ*dist x y ≤ κ/r n*(2*(l⁻¹*dist x y)/3) :=
      (mul_le_mul_of_nonneg_right h dist_nonneg).trans_eq (by field_simp [hl.ne',(hr n).ne'] <;> ring)
    rw [neg_mul,neg_mul]
    exact neg_le_neg hPos
  have hPair : |⟪f,S n g⟫_ℝ| ≤ l^2*‖⟪u,R v⟫_ℂ‖ := by
    have hEq : ⟪f,S n g⟫_ℝ = l^2* (⟪u,R v⟫_ℂ).re := by
      change ⟪f,rareCenteredRealize
        (rareScaledScreenedInverse l m ((r n)^2) hm (pow_pos (hr n) 2) ((U n).operator (ω n))) g⟫_ℝ = _
      rw [rareCenteredRealize_inner_eq_restriction]
      have hu : J u = rareCenteredComplexRestriction l f := J.apply_symm_apply _
      have hv : J v = rareCenteredComplexRestriction l g := J.apply_symm_apply _
      rw [← hu,← hv,rareScaledScreenedInverse_apply,inner_smul_right,J.inner_map_map,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [hEq,abs_mul,abs_of_nonneg (sq_nonneg l)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg l)
  have hPair' := norm_inner_radial_weight_le (hr n) hSmall.le hκ.le X Y u (R v)
  have hPair'' : ‖⟪u,R v⟫_ℂ‖ ≤
      Real.exp (-γ*dist x y)*(F*Real.exp κ*‖h‖)*((2/δ)*(r n)^2*(G*Real.exp κ*‖k‖)) :=
    hPair'.trans (mul_le_mul (mul_le_mul hExp hU (norm_nonneg _) (Real.exp_nonneg _))
      (hW.trans (mul_le_mul_of_nonneg_left hV (by positivity))) (norm_nonneg _) (by positivity))
  have hLr : (l*r n)^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg hl.le (hr n).le) hHi.le _
  calc
    _ ≤ l^2*(Real.exp (-γ*dist x y)*(F*Real.exp κ*‖h‖)*((2/δ)*(r n)^2*(G*Real.exp κ*‖k‖))) :=
      hPair.trans (mul_le_mul_of_nonneg_left hPair'' (sq_nonneg l))
    _ = (l*r n)^2*((2/δ)*(Real.exp (-γ*dist x y)*(F*Real.exp κ*‖h‖)*(G*Real.exp κ*‖k‖))) := by ring
    _ ≤ (2:ℝ)^2*((2/δ)*(Real.exp (-γ*dist x y)*(F*Real.exp κ*‖h‖)*(G*Real.exp κ*‖k‖))) :=
      mul_le_mul_of_nonneg_right hLr (by positivity)
    _ = _ := by dsimp only [C]; ring

end FixedMass
