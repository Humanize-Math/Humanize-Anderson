import FixedMass.PhysicalRoughCutoffPoint
import FixedMass.PhysicalRoughGapMoments
import FixedMass.PhysicalCandidateGrid
import FixedMass.RoughIntegralMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Uniform moment propagation across an interval of fixed physical
screening, with the local supremum taken after the cutoff change. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance roughCutoffUnitTorusNegInvariant : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  change Measure.map (fun x : Fin 4 → AddCircle (1 : ℝ) ↦ -x) volume = volume
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle (1 : ℝ))))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle (1 : ℝ))))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle (1 : ℝ))))).map_eq

private def roughCutoffDensity (R s : ℝ) (u : UnitTorus) : ℝ :=
  uvScaledRelativeWeight R 16 u * compactTorusHeat4 1 s u

private theorem roughCutoffDensity_nonneg {R : ℝ} (hR : 0 < R) (s : ℝ) (u : UnitTorus) :
    0 ≤ roughCutoffDensity R s u :=
  mul_nonneg (zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 u)) (periodHeat4Real_nonneg _ _ _)

private theorem roughCutoffDensity_continuous (R : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (roughCutoffDensity R s) :=
  (uvScaledRelativeWeight_continuous R 16 1).mul (uvCompactTorusHeat4_continuous hs)

private def roughCutoffMeasure (R s : ℝ) : Measure UnitTorus :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (roughCutoffDensity R s u))

private theorem roughCutoffMeasure_finite (R : ℝ) {s : ℝ} (hs : 0 < s) :
    IsFiniteMeasure (roughCutoffMeasure R s) := by
  obtain ⟨D,hD⟩ := (isCompact_range (roughCutoffDensity_continuous R hs)).bddAbove
  apply isFiniteMeasure_withDensity
  have h := lintegral_mono (μ := (volume : Measure UnitTorus)) (g := fun _ ↦ ENNReal.ofReal D)
    (fun u ↦ ENNReal.ofReal_le_ofReal (hD ⟨u,rfl⟩))
  rw [lintegral_const] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

private theorem roughCutoffMeasure_integral {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (f : UnitTorus → ℝ) :
    (∫ u, f u ∂roughCutoffMeasure R s) = ∫ u, roughCutoffDensity R s u * f u := by
  rw [roughCutoffMeasure,integral_withDensity_eq_integral_toReal_smul
    (roughCutoffDensity_continuous R hs).measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (roughCutoffDensity_nonneg hR s _),smul_eq_mul]

private theorem roughCutoffMeasure_mass_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R s : ℝ}, 0 < R → 0 < s → s ≤ R^2 →
      (roughCutoffMeasure R s).real univ ≤ B := by
  obtain ⟨J,hJ,hHeat⟩ := compactTorusHeat4_scaled_weighted 16
  refine ⟨J*2^16,by positivity,?_⟩
  intro R s hR hs hS
  have hSqrt : Real.sqrt s ≤ R := (Real.sqrt_le_iff).2 ⟨hR.le,hS⟩
  have hRatio : Real.sqrt s / R ≤ 1 := (div_le_one hR).2 hSqrt
  have hMass := roughCutoffMeasure_integral hR hs (fun _ ↦ 1)
  rw [integral_const,smul_eq_mul,mul_one] at hMass
  simp only [mul_one] at hMass
  rw [hMass]
  exact (hHeat hR hs).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 1+Real.sqrt s/R ≤ 2 by linarith only [hRatio]) 16) hJ)

private theorem shifted_physicalRoughEnvelope_integral {t r R s : ℝ} (ht : 0 < t)
    (hR : 0 < R) (hs : 0 < s) (V : UnitTorusOperator) (x : UnitTorus) :
    physicalRoughSmoothedEnvelope ht r R s V x =
      ∫ u, physicalRoughKernelSupremum ht r V (x-u) ∂roughCutoffMeasure R s := by
  rw [roughCutoffMeasure_integral hR hs]
  let F (u : UnitTorus) := roughCutoffDensity R s u * physicalRoughKernelSupremum ht r V (x-u)
  change physicalRoughSmoothedEnvelope ht r R s V x = ∫ u, F u
  rw [← integral_sub_left_eq_self F volume x]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change (roughCutoffDensity R s (x-z)) * physicalRoughKernelSupremum ht r V z = F (x-z)
    dsimp only [F]
    rw [show x-(x-z) = z by abel]

private theorem roughSupremum_le_grid_sum {t r R : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hR₂ : R ≤ 2*r) (V : UnitTorusOperator) {x z : UnitTorus} (hz : z ∈ Metric.closedBall x (2*R))
    (u : UnitTorus) {N : ℕ} (J : Finset (Fin 4 → Fin N))
    (hCover : ∀ a ∈ Metric.closedBall x (6*r), ∃ i ∈ J,
      a ∈ Metric.closedBall (unitScreeningGridCentre N i) r) :
    physicalRoughKernelSupremum ht r V (z-u) ≤
      ∑ i ∈ J, physicalRoughKernelSupremum ht r V (unitScreeningGridCentre N i-u) := by
  classical
  apply (physicalRoughKernelSupremum_le_iff ht hr V (z-u)).2
  intro a ha b
  have hShift : dist (a+u) z ≤ 2*r := by
    have h := Metric.mem_closedBall.mp ha
    rw [dist_eq_norm,show a-(z-u) = a+u-z by abel] at h
    simpa only [dist_eq_norm] using h
  have hLoc : a+u ∈ Metric.closedBall x (6*r) := Metric.mem_closedBall.mpr
    ((dist_triangle (a+u) z x).trans (by linarith only [hShift,Metric.mem_closedBall.mp hz,hR₂]))
  obtain ⟨i,hi,ha'⟩ := hCover (a+u) hLoc
  have hLoc' : a ∈ Metric.closedBall (unitScreeningGridCentre N i-u) (2*r) := by
    have h := Metric.mem_closedBall.mp ha'
    rw [dist_eq_norm,show a+u-unitScreeningGridCentre N i =
      a-(unitScreeningGridCentre N i-u) by abel] at h
    exact Metric.mem_closedBall.mpr ((show dist a (unitScreeningGridCentre N i-u) ≤ r by
      simpa only [dist_eq_norm] using h).trans (by linarith only [hr]))
  exact ((physicalRoughKernelSupremum_le_iff ht hr V _).1 le_rfl a hLoc' b).trans
    (Finset.single_le_sum (f := fun i ↦ physicalRoughKernelSupremum ht r V (unitScreeningGridCentre N i-u))
      (fun i _ ↦ physicalRoughKernelSupremum_nonneg ht hr V _) hi)

set_option maxHeartbeats 2600000 in
theorem exists_eLpNorm_physicalRoughKernelSupremum_le_of_cutoff_change {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1/10) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {r R : ℝ} (hr : 0 < r) (hRr : r < R), R ≤ 2*r → R ≤ 1 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω) ∧
        physicalScreeningGapAt m hm (hr.trans hRr) δ (U.operator ω)) →
      ∀ {p : ℕ}, 0 < p → ∀ {b : ℝ}, 0 ≤ b →
      let ta := mul_pos hα (pow_pos hr 2)
      let tb := mul_pos hα (pow_pos (hr.trans hRr) 2)
      let V (ω : Ω) := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)
      let W (ω : Ω) := effectivePotential (cutoffGreen m (R^2) hm (pow_pos (hr.trans hRr) 2)) (U.operator ω)
      Measurable (fun q : Ω × (UnitTorus × UnitTorus) ↦ physicalHeatSmoothedKernel ta (V q.1) q.2) →
      (∀ x, eLpNorm (fun ω ↦ physicalRoughKernelSupremum ta r (V ω) x) p P ≤ ENNReal.ofReal b) →
      ∀ x, eLpNorm (fun ω ↦ physicalRoughKernelSupremum tb R (W ω) x) p P ≤ ENNReal.ofReal (C*b) := by
  obtain ⟨A,hA,hPoint⟩ := exists_physicalRoughKernelEnvelope_le_of_cutoff_change hm hδ hα hα₁
  obtain ⟨B,hB,hMass⟩ := roughCutoffMeasure_mass_le
  obtain ⟨D,hD,hBound⟩ := exists_physicalRoughKernelEnvelope_le_of_gap hm hδ hα
  refine ⟨A*(66^4*B),by positivity,?_⟩
  intro Ω _ P _ r R hr hRr hR₂ hR₁ hπ hTime U hGap p hp b hb ta tb V W hMeas hMom x
  classical
  have hR : 0 < R := hr.trans hRr
  have hr₁ : r ≤ 1 := hRr.le.trans hR₁
  obtain ⟨N,J,_,_,_,hCover,hCard⟩ := exists_unitScreeningGrid_local_cover hr hr₁
    (show r ≤ 6*r by linarith only [hr]) x
  have hRatio : 6*r/r = 6 := by field_simp
  have hJ : (J.card : ℝ) ≤ 66^4 := hCard.trans_eq (by rw [hRatio]; norm_num)
  let s := α*(R^2-r^2)
  have hs : 0 < s := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hRr hr.le (by decide)))
  have hS : s ≤ R^2 := by
    dsimp only [s]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg r)) hα.le).trans
      (mul_le_of_le_one_left (sq_nonneg R) (by linarith only [hα₁]))
  let ν := roughCutoffMeasure R s
  letI : IsFiniteMeasure ν := roughCutoffMeasure_finite R hs
  let F (i : Fin 4 → Fin N) (ω : Ω) (u : UnitTorus) :=
    physicalRoughKernelSupremum ta r (V ω) (unitScreeningGridCentre N i-u)
  let Y (i : Fin 4 → Fin N) (ω : Ω) := ∫ u, F i ω u ∂ν
  let S : Ω → ℝ := ∑ i ∈ J, Y i
  have hJoint : Measurable (fun q : Ω × UnitTorus ↦ physicalRoughKernelSupremum ta r (V q.1) q.2) :=
    measurable_physicalRoughKernelSupremum_joint ta hr V hMeas
  have hFm (i : Fin 4 → Fin N) : Measurable (uncurry (F i)) := by
    let a (q : Ω × UnitTorus) : Ω × UnitTorus := (q.1,unitScreeningGridCentre N i-q.2)
    have ha₂ : Measurable (fun q : Ω × UnitTorus ↦ unitScreeningGridCentre N i-q.2) :=
      measurable_const.sub measurable_snd
    have ha : Measurable a := measurable_fst.prodMk ha₂
    change Measurable ((fun q : Ω × UnitTorus ↦ physicalRoughKernelSupremum ta r (V q.1) q.2) ∘ a)
    exact hJoint.comp ha
  have hF₀ (i : Fin 4 → Fin N) (ω : Ω) (u : UnitTorus) : 0 ≤ F i ω u :=
    physicalRoughKernelSupremum_nonneg ta hr (V ω) _
  have hY (i : Fin 4 → Fin N) : Measurable (Y i) :=
    (hFm i).stronglyMeasurable.integral_prod_right'.measurable
  have hπr : 2*Real.pi*r ≤ 1 :=
    (mul_le_mul_of_nonneg_left hRr.le (by positivity)).trans hπ
  have hTimer : 4*(α*r^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le hRr.le 2) hα.le) (by positivity)).trans hTime
  have hXb : ∀ᵐ ω ∂P, ∀ z, physicalRoughKernelSupremum ta r (V ω) z ≤ D :=
    hGap.mono fun ω hω z ↦ (physicalRoughKernelSupremum_le_iff ta hr (V ω) z).2 fun a _ y ↦
      hBound hr hr₁ hπr hTimer U ω hω.1 a y
  have hYb (i : Fin 4 → Fin N) : eLpNorm (Y i) p P ≤ ENNReal.ofReal (B*b) := by
    refine (eLpNorm_integral_le_of_uniform P ν (F i) (hFm i) (hF₀ i) hb
      (hXb.mono fun ω hω u ↦ hω _) hp (fun u ↦ hMom _)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hMass hR hs hS) hb)
  have hSnorm : eLpNorm S p P ≤ ENNReal.ofReal (66^4*B*b) := by
    have hp₁ : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
    calc
      _ ≤ ∑ i ∈ J, eLpNorm (Y i) p P :=
        eLpNorm_sum_le (fun i _ ↦ (hY i).aestronglyMeasurable) hp₁
      _ ≤ ∑ _ ∈ J, ENNReal.ofReal (B*b) := Finset.sum_le_sum fun i _ ↦ hYb i
      _ = ENNReal.ofReal ((J.card : ℝ)*(B*b)) := by
        rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hJ (by positivity)).trans_eq (by ring))
  have hLater : ∀ᵐ ω ∂P, ‖physicalRoughKernelSupremum tb R (W ω) x‖ ≤ (A • S) ω := by
    filter_upwards [hGap,hXb] with ω hω hωb
    rw [Real.norm_of_nonneg (physicalRoughKernelSupremum_nonneg tb hR (W ω) x)]
    apply (physicalRoughKernelSupremum_le_iff tb hR (W ω) x).2
    intro z hz y
    have hZi : Integrable (fun u ↦ physicalRoughKernelSupremum ta r (V ω) (z-u)) ν := by
      have hPair : Measurable (fun u : UnitTorus ↦ (ω,z-u)) :=
        measurable_const.prodMk (measurable_const.sub measurable_id)
      have hZm : Measurable (fun u : UnitTorus ↦ physicalRoughKernelSupremum ta r (V ω) (z-u)) := by
        change Measurable ((fun q : Ω × UnitTorus ↦ physicalRoughKernelSupremum ta r (V q.1) q.2) ∘
          (fun u ↦ (ω,z-u)))
        exact hJoint.comp hPair
      exact (integrable_const D).mono' hZm.aestronglyMeasurable (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (physicalRoughKernelSupremum_nonneg ta hr (V ω) _)]; exact hωb _)
    have hFi (i : Fin 4 → Fin N) : Integrable (F i ω) ν := by
      have hFim := (hFm i).comp (measurable_const.prodMk measurable_id :
        Measurable (fun u : UnitTorus ↦ (ω,u)))
      exact (integrable_const D).mono' hFim.aestronglyMeasurable (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (hF₀ i ω u)]; exact hωb _)
    have hWindow : physicalRoughSmoothedEnvelope ta r R s (V ω) z ≤ S ω := by
      rw [shifted_physicalRoughEnvelope_integral ta hR hs]
      have hSumI : Integrable (fun u ↦ ∑ i ∈ J, F i ω u) ν := by
        exact integrable_finset_sum J (fun i _ ↦ hFi i)
      calc
        _ ≤ ∫ u, ∑ i ∈ J, F i ω u ∂ν := integral_mono hZi hSumI (fun u ↦
            roughSupremum_le_grid_sum ta hr hR₂ (V ω) hz u J hCover)
        _ = _ := by
          rw [integral_finset_sum J (fun i _ ↦ hFi i)]
          simp only [S,Finset.sum_apply,Y]
    exact (hPoint hr hRr hR₂ hR₁ hπ hTime U ω hω.1 hω.2 z y).trans
      (mul_le_mul_of_nonneg_left hWindow hA)
  refine (eLpNorm_mono_ae_real hLater).trans ?_
  rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg hA]
  exact (mul_le_mul_left' hSnorm _).trans_eq (by rw [← ENNReal.ofReal_mul hA]; congr 1; ring)

end FixedMass
