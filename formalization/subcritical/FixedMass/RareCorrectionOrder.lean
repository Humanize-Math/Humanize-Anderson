import FixedMass.RareRayleighPhysicalNorm
import FixedMass.RareTightFreeOperators

/-! Positivity, symmetry and cutoff-time order for the actual Euclidean
free correction used by the Rayleigh comparison. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem rareTorusCorrection_repr {L m t : ℝ} [Fact (0 < L)] (hm : 0 < m) (ht : 0 < t)
    (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (rareTorusCorrection L m t hm ht f) k =
      (correctionSymbol t (rareMassiveTorusFrequency L m k) : ℂ) * (torusOperatorFourierBasis L).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

theorem correctionSymbol_antitone {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) :
    correctionSymbol b x ≤ correctionSymbol a x := by
  have hPos : 0 < Real.exp (a*x)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hx))
  exact div_le_div_of_nonneg_left hx.le hPos (sub_le_sub_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hx.le)) 1)

theorem rareTorusCorrection_inner_symmetric {L m t : ℝ} [Fact (0 < L)] (hm : 0 < m) (ht : 0 < t)
    (x y : PhysicalTorusL2 L) :
    ⟪x,rareTorusCorrection L m t hm ht y⟫_ℂ = ⟪rareTorusCorrection L m t hm ht x,y⟫_ℂ := by
  let e := (torusOperatorFourierBasis L).repr
  rw [← e.inner_map_map x,← e.inner_map_map (rareTorusCorrection L m t hm ht x),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  change ⟪e x k,e (rareTorusCorrection L m t hm ht y) k⟫_ℂ =
    ⟪e (rareTorusCorrection L m t hm ht x) k,e y k⟫_ℂ
  simp only [e,rareTorusCorrection_repr,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem rareTorusCorrection_form_sum {L m t : ℝ} [Fact (0 < L)] (hm : 0 < m) (ht : 0 < t)
    (x : PhysicalTorusL2 L) :
    HasSum (fun k : Grid 4 => correctionSymbol t (rareMassiveTorusFrequency L m k) *
      ‖(torusOperatorFourierBasis L).repr x k‖ ^ (2 : ℕ))
      (⟪x,rareTorusCorrection L m t hm ht x⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis L).repr
  let A := rareTorusCorrection L m t hm ht
  have h : HasSum (fun k : Grid 4 => ⟪e x k,e (A x) k⟫_ℂ) ⟪e x,e (A x)⟫_ℂ :=
    lp.hasSum_inner (e x) (e (A x))
  have h' := Complex.reCLM.hasSum h
  convert h' using 1
  · funext k
    change _ = (⟪e x k,e (A x) k⟫_ℂ).re
    rw [show e (A x) k = (correctionSymbol t (rareMassiveTorusFrequency L m k) : ℂ) • e x k
      from rareTorusCorrection_repr hm ht x k,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (correctionSymbol t (rareMassiveTorusFrequency L m k) * ·)
      (norm_sq_eq_re_inner (𝕜 := ℂ) (e x k))
  · exact (congrArg Complex.re (e.inner_map_map x (A x))).symm

theorem rareTorusCorrection_form_nonneg {L m t : ℝ} [Fact (0 < L)] (hm : 0 < m) (ht : 0 < t)
    (x : PhysicalTorusL2 L) : 0 ≤ (⟪x,rareTorusCorrection L m t hm ht x⟫_ℂ).re := by
  rw [← (rareTorusCorrection_form_sum hm ht x).tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (correctionSymbol_pos ht (rareMassiveTorusFrequency_pos hm k)).le (sq_nonneg _)

theorem rareTorusCorrection_form_antitone {L m a b : ℝ} [Fact (0 < L)] (hm : 0 < m) (ha : 0 < a)
    (hab : a ≤ b) (x : PhysicalTorusL2 L) :
    (⟪x,rareTorusCorrection L m b hm (ha.trans_le hab) x⟫_ℂ).re ≤
      (⟪x,rareTorusCorrection L m a hm ha x⟫_ℂ).re := by
  have ha' := rareTorusCorrection_form_sum hm ha x
  have hb' := rareTorusCorrection_form_sum hm (ha.trans_le hab) x
  rw [← ha'.tsum_eq,← hb'.tsum_eq]
  exact hb'.summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right
    (correctionSymbol_antitone ha hab (rareMassiveTorusFrequency_pos hm k)) (sq_nonneg _)) ha'.summable

/-- The Euclidean bounded correction at a positive cutoff time. -/
def rareEuclideanCorrection {t : ℝ} (ht : 0 < t) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  (exists_rareEuclideanFreeOperators_with_norm_of_tight_weak ht).choose_spec.choose

theorem rareEuclideanCorrection_norm_le {t : ℝ} (ht : 0 < t) : ‖rareEuclideanCorrection ht‖ ≤ t⁻¹ :=
  (exists_rareEuclideanFreeOperators_with_norm_of_tight_weak ht).choose_spec.choose_spec.2.1

theorem tendsto_rareCenteredCorrection_of_tight_weak
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 < m n)
    (hs₀ : ∀ n, 0 < s n) {t : ℝ} (ht : 0 < t)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) :
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusCorrection (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (u n))
      atTop (𝓝 (rareEuclideanCorrection ht f)) :=
  ((exists_rareEuclideanFreeOperators_with_norm_of_tight_weak ht).choose_spec.choose_spec.2.2
    L m s hL₀ hm₀ hs₀ hL hm hs u f B hB hU hWeak hTight).2

theorem tendsto_rareCenteredCorrection
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 < m n)
    (hs₀ : ∀ n, 0 < s n) {t : ℝ} (ht : 0 < t)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (f : EuclideanRealL2) :
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusCorrection (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) f)
      atTop (𝓝 (rareEuclideanCorrection ht f)) := by
  refine tendsto_rareCenteredCorrection_of_tight_weak L m s hL₀ hm₀ hs₀ ht hL hm hs (fun _ => f) f
    (norm_nonneg f) (fun _ => le_rfl) (fun _ => tendsto_const_nhds) fun ε hε => ?_
  obtain ⟨n,hn⟩ := ((tendsto_rareL2_square_tail f 0).eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  exact ⟨0+(n : ℝ),.of_forall fun _ => hn⟩

private theorem rareCorrection_baseline (t : ℝ) (ht : 0 < t) (f : EuclideanRealL2) :
    let L (n : ℕ) : ℝ := n+1
    let m (n : ℕ) : ℝ := (L n)⁻¹
    let hL₀ (n : ℕ) : Fact (0 < L n) := ⟨by dsimp only [L]; positivity⟩
    let hm₀ (n : ℕ) : 0 < m n := inv_pos.mpr (hL₀ n).out
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusCorrection (L n) (m n) t (hL₀ n) (hm₀ n) ht) f) atTop (𝓝 (rareEuclideanCorrection ht f)) := by
  intro L m hL₀ hm₀
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) r] with n hn
    dsimp only [L]
    linarith only [hn]
  exact tendsto_rareCenteredCorrection L m (fun _ => t) hL₀ hm₀ (fun _ => ht)
    ht hL (tendsto_inv_atTop_zero.comp hL) tendsto_const_nhds f

theorem rareEuclideanCorrection_form_nonneg {t : ℝ} (ht : 0 < t) (f : EuclideanRealL2) :
    0 ≤ ⟪f,rareEuclideanCorrection ht f⟫_ℝ := by
  have h := rareCorrection_baseline t ht f
  dsimp only at h
  have hNorm : Tendsto _ atTop (𝓝 ⟪f,rareEuclideanCorrection ht f⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto (rareEuclideanCorrection ht f) |>.comp h
  refine ge_of_tendsto' hNorm fun n => ?_
  let L : ℝ := n+1
  letI : Fact (0 < L) := ⟨by dsimp only [L]; positivity⟩
  let M := rareTorusCorrection L L⁻¹ t (inv_pos.mpr (Fact.out : 0 < L)) ht
  change 0 ≤ ⟪f,centeredTorusOperator (rareRealOperator M) f⟫_ℝ
  rw [centeredTorusOperator_inner,rareRealOperator_inner_eq_re]
  exact rareTorusCorrection_form_nonneg _ _ _

theorem rareEuclideanCorrection_inner_symmetric {t : ℝ} (ht : 0 < t) (f g : EuclideanRealL2) :
    ⟪f,rareEuclideanCorrection ht g⟫_ℝ = ⟪rareEuclideanCorrection ht f,g⟫_ℝ := by
  have h := rareCorrection_baseline t ht g
  have h' := rareCorrection_baseline t ht f
  dsimp only at h h'
  have h₁ : Tendsto _ atTop (𝓝 ⟪f,rareEuclideanCorrection ht g⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto (rareEuclideanCorrection ht g) |>.comp h
  have h₂ : Tendsto _ atTop (𝓝 ⟪g,rareEuclideanCorrection ht f⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto (rareEuclideanCorrection ht f) |>.comp h'
  rw [real_inner_comm g (rareEuclideanCorrection ht f)]
  refine tendsto_nhds_unique h₁ (h₂.congr' (.of_forall fun n => ?_))
  let L : ℝ := n+1
  letI : Fact (0 < L) := ⟨by dsimp only [L]; positivity⟩
  let M := rareTorusCorrection L L⁻¹ t (inv_pos.mpr (Fact.out : 0 < L)) ht
  change ⟪g,centeredTorusOperator (rareRealOperator M) f⟫_ℝ =
    ⟪f,centeredTorusOperator (rareRealOperator M) g⟫_ℝ
  rw [centeredTorusOperator_inner,centeredTorusOperator_inner,rareRealOperator_inner_eq_re,
    rareRealOperator_inner_eq_re,rareTorusCorrection_inner_symmetric (inv_pos.mpr (Fact.out : 0 < L)) ht,
    ← Complex.conj_re,inner_conj_symm]

theorem rareEuclideanCorrection_form_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (f : EuclideanRealL2) :
    ⟪f,rareEuclideanCorrection (ha.trans_le hab) f⟫_ℝ ≤ ⟪f,rareEuclideanCorrection ha f⟫_ℝ := by
  have h := rareCorrection_baseline b (ha.trans_le hab) f
  have h' := rareCorrection_baseline a ha f
  dsimp only at h h'
  have h₁ : Tendsto _ atTop (𝓝 ⟪f,rareEuclideanCorrection (ha.trans_le hab) f⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto _ |>.comp h
  have h₂ : Tendsto _ atTop (𝓝 ⟪f,rareEuclideanCorrection ha f⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto _ |>.comp h'
  refine le_of_tendsto_of_tendsto' h₁ h₂ fun n => ?_
  let L : ℝ := n+1
  letI : Fact (0 < L) := ⟨by dsimp only [L]; positivity⟩
  let hM : 0 < L⁻¹ := inv_pos.mpr (Fact.out : 0 < L)
  let C := rareTorusCorrection L L⁻¹ a hM ha
  let D := rareTorusCorrection L L⁻¹ b hM (ha.trans_le hab)
  change ⟪f,centeredTorusOperator (rareRealOperator D) f⟫_ℝ ≤
    ⟪f,centeredTorusOperator (rareRealOperator C) f⟫_ℝ
  rw [centeredTorusOperator_inner,centeredTorusOperator_inner,rareRealOperator_inner_eq_re,
    rareRealOperator_inner_eq_re]
  exact rareTorusCorrection_form_antitone hM ha hab _

end FixedMass
