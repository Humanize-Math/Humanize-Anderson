import FixedMass.RareEuclideanHeat
import PAM4D.HeatOrigin
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Strong continuity of the Euclidean heat operator at zero. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def rareEuclideanHeatAtTime (t : ℝ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  if ht : 0 < t then rareEuclideanHeat ht else 1

theorem rareEuclideanHeatAtTime_norm_le (t : ℝ) : ‖rareEuclideanHeatAtTime t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [rareEuclideanHeatAtTime,dif_pos ht]
    exact rareEuclideanHeat_norm_le ht
  · rw [rareEuclideanHeatAtTime,dif_neg ht]
    exact ContinuousLinearMap.norm_id_le

def rareScaledHeatFn (t : ℝ) (g : Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  ∫ z : Coordinates 4, euclideanHeat4 1 z * g (x - Real.sqrt t • z)

theorem rareEuclideanHeat_integral_scaled {t : ℝ} (ht : 0 < t) (f : Coordinates 4 → ℝ) (x : Coordinates 4) :
    (∫ y : Coordinates 4, euclideanHeat4 t (x-y) * f y) = rareScaledHeatFn t f x := by
  let F (z : Coordinates 4) := euclideanHeat4 t z * f (x-z)
  have hShift := integral_sub_left_eq_self F (volume : Measure (Coordinates 4)) x
  simp only [F,sub_sub_cancel] at hShift
  rw [hShift]
  let a := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have hdim : Module.finrank ℝ (Coordinates 4) = 4 := by
    change Module.finrank ℝ (Fin 4 → ℝ) = 4
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hJac := Measure.integral_comp_smul_of_nonneg (volume : Measure (Coordinates 4)) F a (hR := ha.le)
  rw [hdim,smul_eq_mul] at hJac
  have hEq (z : Coordinates 4) : F (a • z) = a⁻¹ ^ 4 * (euclideanHeat4 1 z * f (x-a • z)) := by
    dsimp only [F]
    rw [show t = a ^ 2 * 1 by rw [mul_one,Real.sq_sqrt ht.le],euclideanHeat4_dilation ha, mul_assoc]
  simp only [hEq,integral_const_mul,inv_pow] at hJac
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ha.ne')) hJac).symm

theorem rareScaledHeatFn_bound (t : ℝ) (g : Coordinates 4 → ℝ)
    {B : ℝ} (hG : ∀ x, ‖g x‖ ≤ B) (x : Coordinates 4) :
    ‖rareScaledHeatFn t g x‖ ≤ B := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((euclideanHeat4_integrable zero_lt_one).mul_const B) (.of_forall fun z => ?_)).trans_eq ?_)
  · change ‖euclideanHeat4 1 z * g (x - Real.sqrt t • z)‖ ≤ euclideanHeat4 1 z * B
    rw [norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hG _) (euclideanHeat4_nonneg _ _)
  · rw [integral_mul_const,euclideanHeat4_integral zero_lt_one,one_mul]

theorem rareScaledHeatFn_measurable (t : ℝ) {g : Coordinates 4 → ℝ} (hg : Measurable g) :
    Measurable (rareScaledHeatFn t g) :=
  ((((euclideanHeat4_measurable 1).comp measurable_snd).mul
    (hg.comp (measurable_fst.sub (measurable_const.smul measurable_snd)))).stronglyMeasurable.integral_prod_right').measurable

theorem tendsto_rareScaledHeatFn_zero (g : Coordinates 4 → ℝ) (hg : Continuous g)
    {B : ℝ} (hG : ∀ x, ‖g x‖ ≤ B) (x : Coordinates 4) :
    Tendsto (fun t => rareScaledHeatFn t g x) (𝓝 0) (𝓝 (g x)) := by
  let K := euclideanHeat4 1
  let F (t : ℝ) (z : Coordinates 4) := K z * g (x - Real.sqrt t • z)
  let G (z : Coordinates 4) := K z * g x
  have hF (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    ((euclideanHeat4_measurable 1).mul (hg.measurable.comp
      (measurable_const.sub (measurable_const.smul measurable_id)))).aestronglyMeasurable
  have hBound (t : ℝ) : ∀ᵐ z ∂(volume : Measure (Coordinates 4)), ‖F t z‖ ≤ K z * B := .of_forall fun z => by
    dsimp only [F,K]
    rw [norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hG _) (euclideanHeat4_nonneg _ _)
  have hPoint (z : Coordinates 4) : Tendsto (fun t => F t z) (𝓝 0) (𝓝 (G z)) := by
    have h : Continuous (fun t : ℝ => F t z) := continuous_const.mul (hg.comp
      (continuous_const.sub (Real.continuous_sqrt.smul continuous_const)))
    have h' := h.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt] at h'
    simpa only [F,G,Real.sqrt_zero,zero_smul,sub_zero] using h'
  have h := tendsto_integral_filter_of_dominated_convergence (fun z => K z * B)
    (.of_forall hF) (.of_forall hBound) ((euclideanHeat4_integrable zero_lt_one).mul_const B)
    (.of_forall hPoint)
  have hi : (∫ z, G z) = g x := by
    dsimp only [G,K]
    rw [integral_mul_const,euclideanHeat4_integral zero_lt_one,one_mul]
  rw [hi] at h
  exact h

theorem rareEuclideanHeatAtTime_coe_of_toLp (t : ℝ) (g : Coordinates 4 → ℝ)
    (hg : MemLp g 2 volume) :
    ⇑(rareEuclideanHeatAtTime t (hg.toLp g)) =ᵐ[(volume : Measure (Coordinates 4))]
      rareScaledHeatFn t g := by
  by_cases ht : 0 < t
  · rw [rareEuclideanHeatAtTime,dif_pos ht]
    refine (rareEuclideanHeat_coe ht (hg.toLp g)).trans (.of_forall fun x => ?_)
    refine Eq.trans ?_ (rareEuclideanHeat_integral_scaled ht g x)
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    change euclideanHeat4 t (x-y) * hg.toLp g y = _
    rw [hy]
  · rw [rareEuclideanHeatAtTime,dif_neg ht]
    refine hg.coeFn_toLp.trans (.of_forall fun x => ?_)
    rw [rareScaledHeatFn,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
    simp only [zero_smul,sub_zero,integral_mul_const,euclideanHeat4_integral zero_lt_one,one_mul]

private theorem tendsto_rareEuclideanHeatAtTime_zero_of_compact
    (g : Coordinates 4 → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) (hLp : MemLp g 2 volume) :
    Tendsto (fun t => rareEuclideanHeatAtTime t (hLp.toLp g)) (𝓝 0) (𝓝 (hLp.toLp g)) := by
  let u := hLp.toLp g
  let V (t : ℝ) := rareEuclideanHeatAtTime t u
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  have hG (x : Coordinates 4) : ‖g x‖ ≤ M := by
    by_cases h : x ∈ tsupport g
    · exact (hB x h).trans (le_max_right _ _)
    · have hZ : g x = 0 := by
        by_contra hn
        exact h (subset_closure (show x ∈ Function.support g from hn))
      rw [hZ,norm_zero]
      exact hM
  let F (t : ℝ) (x : Coordinates 4) := g x * rareScaledHeatFn t g x
  have hF (t : ℝ) : AEStronglyMeasurable (F t) volume := by
    have hMeas : StronglyMeasurable (rareScaledHeatFn t g) :=
      (((euclideanHeat4_measurable 1).comp measurable_snd).mul
        (hg.measurable.comp (measurable_fst.sub (measurable_const.smul measurable_snd)))).stronglyMeasurable.integral_prod_right'
    exact (hg.stronglyMeasurable.mul hMeas).aestronglyMeasurable
  have hBound (t : ℝ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖F t x‖ ≤ ‖g x‖ * M := .of_forall fun x => by
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (rareScaledHeatFn_bound t g hG x) (norm_nonneg _)
  have hInt : Integrable (fun x => ‖g x‖ * M) := (hg.integrable_of_hasCompactSupport hc).norm.mul_const M
  have hPoint (x : Coordinates 4) : Tendsto (fun t => F t x) (𝓝 0) (𝓝 (g x ^ (2 : ℕ))) := by
    simpa only [pow_two] using (tendsto_rareScaledHeatFn_zero g hg hG x).const_mul (g x)
  have hLim := tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * M)
    (.of_forall hF) (.of_forall hBound) hInt (.of_forall hPoint)
  have hNorm : (∫ x, g x ^ (2 : ℕ)) = ‖u‖ ^ (2 : ℕ) := by
    rw [← rareL2_integral_sq]
    exact integral_congr_ae (hLp.coeFn_toLp.symm.mono fun _ hx => congrArg (fun z : ℝ => z ^ (2 : ℕ)) hx)
  have hPair (t : ℝ) : (∫ x, F t x) = ⟪V t,u⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp,rareEuclideanHeatAtTime_coe_of_toLp t g hLp] with x h₁ h₂
    change F t x = ⟪V t x,u x⟫_ℝ
    rw [h₁,h₂,RCLike.inner_apply',RCLike.conj_to_real]
    exact mul_comm _ _
  rw [hNorm] at hLim
  have hLim' := hLim.congr' (.of_forall hPair)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε₂ : ‖u‖ ^ 2 - ε ^ 2 / 2 < ‖u‖ ^ 2 := by nlinarith only [sq_pos_of_pos hε]
  filter_upwards [hLim'.eventually (lt_mem_nhds hε₂)] with t ht
  change dist (V t) u < ε
  have hContract : ‖V t‖ ≤ ‖u‖ := ((rareEuclideanHeatAtTime t).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le t) (norm_nonneg _)).trans_eq (one_mul _))
  have hSq : ‖V t-u‖ ^ (2 : ℕ) < ε ^ 2 := by
    rw [norm_sub_sq_real]
    linarith only [ht,pow_le_pow_left₀ (norm_nonneg _) hContract 2]
  rw [dist_eq_norm]
  exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hSq

private theorem exists_rareL2_continuousCompact_near (f : EuclideanRealL2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Coordinates 4 → ℝ) (hLp : MemLp g 2 volume),
      Continuous g ∧ HasCompactSupport g ∧ ‖f-hLp.toLp g‖ < ε := by
  have hε₂ : 0 < ε/2 := half_pos hε
  obtain ⟨g,hg,hNorm,hc,hLp⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by decide : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_ne_zero_iff.mpr hε₂)
  refine ⟨g,hLp,hc,hg,?_⟩
  have hAE : ⇑(f-hLp.toLp g) =ᵐ[(volume : Measure (Coordinates 4))] ⇑f - g := by
    filter_upwards [Lp.coeFn_sub f (hLp.toLp g),hLp.coeFn_toLp] with x h₁ h₂
    rw [h₁,Pi.sub_apply,Pi.sub_apply,h₂]
  rw [Lp.norm_def,eLpNorm_congr_ae hAE]
  refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq (ENNReal.toReal_ofReal hε₂.le)).trans_lt ?_
  exact half_lt_self hε

theorem tendsto_rareEuclideanHeatAtTime_zero (f : EuclideanRealL2) :
    Tendsto (fun t => rareEuclideanHeatAtTime t f) (𝓝 0) (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨g,hLp,hg,hSupp,hNear⟩ := exists_rareL2_continuousCompact_near f hε₃
  let v := hLp.toLp g
  have hLim := tendsto_rareEuclideanHeatAtTime_zero_of_compact g hg hSupp hLp
  filter_upwards [((Metric.tendsto_nhds.mp hLim) (ε/3) hε₃)] with t ht
  let P := rareEuclideanHeatAtTime t
  have h₁ : dist (P f) (P v) ≤ ‖f-v‖ := by
    rw [dist_eq_norm,← map_sub]
    exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le t)
      (norm_nonneg (f-v))).trans_eq (one_mul _))
  have h₂ : dist v f = ‖f-v‖ := by rw [dist_comm,dist_eq_norm]
  have hTri := dist_triangle (P f) (P v) f
  have hTri' := dist_triangle (P v) v f
  change dist (P v) v < ε/3 at ht
  change ‖f-v‖ < ε/3 at hNear
  change dist (P f) f < ε
  linarith only [h₁,h₂,hTri,hTri',ht,hNear]

theorem tendsto_rareEuclideanHeatAtTime_apply_of_tendsto_zero {J : Type*} {l : Filter J}
    {t : J → ℝ} {w : J → EuclideanRealL2} {f : EuclideanRealL2}
    (ht : Tendsto t l (𝓝 0)) (hw : Tendsto w l (𝓝 f)) :
    Tendsto (fun j => rareEuclideanHeatAtTime (t j) (w j)) l (𝓝 f) := by
  have hLim := (tendsto_rareEuclideanHeatAtTime_zero f).comp ht
  refine hLim.congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun j => ?_)
    (tendsto_iff_dist_tendsto_zero.mp hw)
  let H := rareEuclideanHeatAtTime (t j)
  change dist (H f) (H (w j)) ≤ dist (w j) f
  rw [dist_comm (H f),dist_eq_norm,dist_eq_norm,← map_sub]
  exact (H.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le (t j))
    (norm_nonneg (w j-f))).trans_eq (one_mul _))

end FixedMass
