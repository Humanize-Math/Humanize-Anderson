import PAM4D.HeatPathRegularity
import PAM4D.UVContinuousCoefficient

/-! Joint continuity of the actual complex heat kernel in the open right half-plane. -/

open Function Filter Set Topology
open scoped Topology ENNReal

noncomputable section
namespace PAM4D

private theorem euclideanHeat4_translate_dom {b : ℝ} (hb : 0 < b) (x y k : Coordinates 4)
    (hxy : squareSum (y-x) < 1) :
    euclideanHeat4 b (y+k) ≤ (4*Real.exp (1/(4*b)))*euclideanHeat4 (2*b) (x+k) := by
  have hSq := uvSquareSum_shift_le x y k
  have hExp : -squareSum (y+k)/(4*b) ≤ 1/(4*b) + -squareSum (x+k)/(4*(2*b)) := by
    rw [show 4*(2*b) = 2*(4*b) by ring,← div_div (-squareSum (x+k)) 2 (4*b),← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hFactor : ((4*Real.pi*b)^2)⁻¹ = 4*((4*Real.pi*(2*b))^2)⁻¹ := by
    field_simp [Real.pi_ne_zero,hb.ne']
    ring
  have hp := Real.exp_le_exp.mpr hExp
  rw [Real.exp_add] at hp
  rw [euclideanHeat4,euclideanHeat4,hFactor]
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)

theorem complexHeat4_continuousAt {z : ℂ×Coordinates 4} (hz : z.1 ≠ 0) :
    ContinuousAt (fun q : ℂ×Coordinates 4 => complexHeat4 q.1 q.2) z := by
  have hp : ContinuousAt (fun q : ℂ×Coordinates 4 => ((((4*Real.pi : ℝ):ℂ)*q.1)⁻¹)^2) z :=
    ((continuousAt_const.mul continuous_fst.continuousAt).inv₀ (mul_ne_zero
      (by exact_mod_cast mul_ne_zero (show (4:ℝ) ≠ 0 by norm_num) Real.pi_ne_zero) hz)).pow _
  have hS : Continuous (fun q : ℂ×Coordinates 4 => ((-(squareSum q.2/4) : ℝ):ℂ)) := by
    unfold squareSum
    fun_prop
  exact hp.mul ((hS.continuousAt.mul (continuous_fst.continuousAt.inv₀ hz)).cexp)

set_option maxHeartbeats 850000 in
theorem periodComplexHeat4_continuousOn {L : ℝ} (hL : 0 < L) :
    ContinuousOn (fun q : ℂ×Coordinates 4 => periodComplexHeat4 L q.1 q.2) {q | 0 < q.1.re} := by
  rintro ⟨t,x⟩ ht
  change 0 < t.re at ht
  have ht₀ : t ≠ 0 := by intro h; simp [h] at ht
  have hn := norm_pos_iff.mpr ht₀
  let κ := t.re/(4*‖t‖)
  let b := 2*‖t‖/κ
  let C := (κ⁻¹^2*16)*(4*Real.exp (1/(4*b)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let F (z : ℂ×Coordinates 4) (k : Grid 4) := complexHeat4 z.1 (z.2+gridPoint L k)
  have hSum := (euclideanHeat4_summable_lattice hL (show 0 < 2*b by positivity) x).1.mul_left C
  have hRe : ∀ᶠ z : ℂ×Coordinates 4 in 𝓝 (t,x), t.re/2 < z.1.re :=
    ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).mem_nhds (by dsimp; linarith))
  have hNorm : ∀ᶠ z : ℂ×Coordinates 4 in 𝓝 (t,x), ‖t‖/2 < ‖z.1‖ ∧ ‖z.1‖ < 2*‖t‖ := by
    have h := continuous_fst.norm.continuousAt (x := (t,x))
    exact h (isOpen_Ioo.mem_nhds (show ‖t‖ ∈ Ioo (‖t‖/2) (2*‖t‖) from ⟨by linarith,by linarith⟩))
  have hX : ∀ᶠ z : ℂ×Coordinates 4 in 𝓝 (t,x), squareSum (z.2-x) < 1 := by
    have h : Continuous (fun z : ℂ×Coordinates 4 => squareSum (z.2-x)) := by unfold squareSum; fun_prop
    exact (isOpen_lt h continuous_const).mem_nhds (by simp [squareSum])
  have hB : ∀ᶠ z in 𝓝 (t,x), ∀ k, ‖F z k‖ ≤ C*euclideanHeat4 (2*b) (x+gridPoint L k) := by
    filter_upwards [hRe,hNorm,hX] with z hRe' hN hX' k
    have hPositive : 0 < ‖z.1‖ := (half_pos hn).trans hN.1
    have hSector : κ*‖z.1‖ ≤ z.1.re := by
      calc
        _ ≤ κ*(2*‖t‖) := mul_le_mul_of_nonneg_left hN.2.le hκ.le
        _ = t.re/2 := by dsimp [κ]; field_simp [hn.ne']; ring
        _ ≤ _ := hRe'.le
    have hRange : ‖z.1‖/κ ≤ b ∧ b ≤ 4*(‖z.1‖/κ) := by
      refine ⟨div_le_div_of_nonneg_right hN.2.le hκ.le,?_⟩
      dsimp [b]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hN.1]) hκ.le
    calc
      _ ≤ κ⁻¹^2 * euclideanHeat4 (‖z.1‖/κ) (z.2+gridPoint L k) :=
        complexHeat4_sector_bound hκ (norm_pos_iff.mp hPositive) hSector _
      _ ≤ κ⁻¹^2 * (16 * euclideanHeat4 b (z.2+gridPoint L k)) :=
        mul_le_mul_of_nonneg_left (euclideanHeat4_interval_time_bound (div_pos hPositive hκ) hRange.1 hRange.2 _) (by positivity)
      _ ≤ C*euclideanHeat4 (2*b) (x+gridPoint L k) := by
        unfold C
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (euclideanHeat4_translate_dom hb x z.2 _ hX') (by norm_num)) (by positivity)
  have hCont (k : Grid 4) : ContinuousAt (fun z => F z k) (t,x) := by
    let g (z : ℂ×Coordinates 4) := (z.1,z.2+gridPoint L k)
    have hg : Continuous g := continuous_fst.prodMk (continuous_snd.add continuous_const)
    exact (complexHeat4_continuousAt (z := g (t,x)) ht₀).comp hg.continuousAt
  exact (tendsto_tsum_of_dominated_convergence hSum (fun k => (hCont k).tendsto) hB).mono_left nhdsWithin_le_nhds

theorem complexHeatProjection_quotient (L : ℝ) [Fact (0 < L)] : IsQuotientMap (torusProjection4 L) := by
  have hOpen : IsOpenMap (torusProjection4 L) :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe) (.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have hCont : Continuous (torusProjection4 L) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hSurj : Surjective (torusProjection4 L) := fun x => ⟨torusRepresentative4 L x,by simp⟩
  exact hOpen.isQuotientMap hCont hSurj

theorem periodComplexHeat4_continuous_space {L : ℝ} (hL : 0 < L) {t : ℂ} (ht : 0 < t.re) :
    Continuous (periodComplexHeat4 L t) := by
  rw [continuous_iff_continuousAt]
  intro x
  let g (w : Coordinates 4) : ℂ×Coordinates 4 := (t,w)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  let U : Set (ℂ×Coordinates 4) := {q | 0 < q.1.re}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hx : g x ∈ U := ht
  have hC : ContinuousAt (fun q : ℂ×Coordinates 4 => periodComplexHeat4 L q.1 q.2) (g x) :=
    ((periodComplexHeat4_continuousOn hL) (g x) hx).continuousAt (hU.mem_nhds hx)
  exact hC.comp hg.continuousAt

theorem compactTorusComplexHeat4_continuous {L : ℝ} [hL : Fact (0 < L)] {t : ℂ} (ht : 0 < t.re) :
    Continuous (compactTorusComplexHeat4 L t) := by
  have hEq : compactTorusComplexHeat4 L t ∘ torusProjection4 L = fun x => periodComplexHeat4 L t x :=
    funext (compactTorusComplexHeat4_projection L t)
  have hC : Continuous (compactTorusComplexHeat4 L t ∘ torusProjection4 L) := by
    rw [hEq]
    exact periodComplexHeat4_continuous_space hL.out ht
  exact (complexHeatProjection_quotient L).continuous_iff.mpr hC

end PAM4D
