import Critical.MaskProbeAxes
import Critical.MaskProbeLimit

/-! Completing a finite list by all signed permutations of its coordinates.
The result is equivariant for both exact torus and fixed Euclidean
normalizations. -/

noncomputable section
namespace Critical.Shield.Pulse
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

namespace Axes
variable (s : Axes)

theorem pull_translate (y : UnitTorus) (u : UnitTorusL2) :
    torusTranslationIsometry y (s.pull u) =
      s.pull (torusTranslationIsometry (s.act y) u) := by
  have hm : MeasurePreserving (fun z : UnitTorus => z-y) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-y))
  apply Lp.ext
  filter_upwards [torusTranslationIsometry_coe y (s.pull u),
    s.pull_coe (torusTranslationIsometry (s.act y) u),
    hm.quasiMeasurePreserving.ae (s.pull_coe u),
    s.act_preserving.quasiMeasurePreserving.ae
      (torusTranslationIsometry_coe (s.act y) u)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,s.act_sub]

def measurableAxes : E ≃ᵐ E where
  toEquiv := s.equiv ℝ
  measurable_toFun := s.act_preserving.measurable
  measurable_invFun := s.back.act_preserving.measurable

theorem heat_invariant (f : E → UnitTorusL2) :
    (∫ x, f (s.act x) ∂heatLaw) = ∫ x, f x ∂heatLaw := by
  have hm : Measurable (fun x => ENNReal.ofReal (euclideanHeat4 1 x)) :=
    ENNReal.continuous_ofReal.measurable.comp (euclideanHeat4_measurable 1)
  have he : MeasurePreserving s.measurableAxes volume volume := s.act_preserving
  simp only [heatLaw,integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ (he.integral_comp'
    (fun x => (ENNReal.ofReal (euclideanHeat4 1 x)).toReal • f x))
  apply integral_congr_ae
  filter_upwards with x
  change _ = (ENNReal.ofReal (euclideanHeat4 1 (s.act x))).toReal • f (s.act x)
  rw [euclideanHeat4,euclideanHeat4,s.act_sq]

end Axes

variable (v : Pulse) (s : Axes)


theorem fixed_real (w : ℝ) (y : UnitTorus) : ∀ᵐ x ∂volume, (v.fixed w y x).im = 0 := by
  let c : ℂ := ((‖v.euclidean v.γ‖⁻¹ : ℝ) : ℂ)
  have he : ∀ᵐ x ∂volume, conj ((c • v.raw w : UnitTorusL2) x) = (c • v.raw w : UnitTorusL2) x := by
    filter_upwards [Lp.coeFn_smul c (v.raw w), v.raw_real w] with x hx hR
    rw [hx,Pi.smul_apply,smul_eq_mul,map_mul,hR]
    simp [c]
  have hm : MeasurePreserving (fun z : UnitTorus => z-y) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-y))
  filter_upwards [torusTranslationIsometry_coe y (c • v.raw w),
    hm.quasiMeasurePreserving.ae he] with x hx hr
  apply Complex.conj_eq_iff_im.mp
  rw [fixed,hx,hr]

theorem fixed_translate (w : ℝ) (x y : UnitTorus) :
    v.fixed w (x+y) = torusTranslationIsometry y (v.fixed w x) := by
  let u := ((‖v.euclidean v.γ‖⁻¹ : ℝ) : ℂ) • v.raw w
  have hm : MeasurePreserving (fun z : UnitTorus => z-y) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-y))
  apply Lp.ext
  filter_upwards [torusTranslationIsometry_coe (x+y) u,
    torusTranslationIsometry_coe y (v.fixed w x),
    hm.quasiMeasurePreserving.ae (torusTranslationIsometry_coe x u)] with z h₁ h₂ h₃
  change v.fixed w (x+y) z = _ at h₁
  change v.fixed w x (z-y) = _ at h₃
  rw [h₁,h₂,h₃,show z - (x+y) = z-y-x by abel]

theorem fixed_norm_le : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ y, ‖v.fixed w y‖ ≤ 2 := by
  filter_upwards [v.fixed_limit zero_lt_one] with w h y
  linarith [(abs_lt.mp (h y)).2]

theorem permute_packet (w : ℝ) (x : E) :
    (v.permute s).packet w x = s.pull (v.packet w (s.act x)) := by
  by_cases hw : 0 < w
  · rw [packet,packet,dif_pos hw,dif_pos hw,moved,moved,v.permute_periodized,
      s.pull_translate,s.act_proj,s.act_smul]
  · simp [packet,hw]

theorem permute_torus (w t : ℝ) : (v.permute s).torus w t = s.pull (v.torus w t) := by
  rw [torus,torus,← s.pull.integral_comp_comm,
    ← s.heat_invariant (fun x => s.pull (v.packet w (Real.sqrt t • x)))]
  apply integral_congr_ae
  filter_upwards with x
  rw [v.permute_packet,s.act_smul]

theorem permute_raw (w : ℝ) : (v.permute s).raw w = s.pull (v.raw w) := by
  rw [← torus_raw,← torus_raw,v.permute_torus]
  rfl

theorem permute_euclidean_norm (t : ℝ) :
    ‖(v.permute s).euclidean t‖ = ‖v.euclidean t‖ := by
  apply tendsto_nhds_unique ((v.permute s).norm_limit t)
  apply (v.norm_limit t).congr'
  exact .of_forall fun w => by simp only [v.permute_torus,LinearIsometry.norm_map]

theorem permute_probe (w : ℝ) (y : UnitTorus) :
    (v.permute s).probe w y = s.pull (v.probe w (s.act y)) := by
  rw [probe,probe,normalized,normalized,v.permute_raw,LinearIsometry.norm_map,
    ← map_smul,s.pull_translate]

theorem permute_fixed (w : ℝ) (y : UnitTorus) :
    (v.permute s).fixed w y = s.pull (v.fixed w (s.act y)) := by
  rw [fixed,fixed,v.permute_raw,v.permute_euclidean_norm,← map_smul,s.pull_translate]
  rfl

theorem permute_twice (r : Axes) :
    (v.permute s).permute r = v.permute (s.compose r) := by
  have he : (fun x : E => v.p (s.act (r.act x))) =
      fun x => v.p ((s.compose r).act x) := by simp only [s.compose_act]
  unfold permute
  congr

variable {m : ℕ}

abbrev size (m : ℕ) := Fintype.card (Fin m × Axes)

def orbit (P : Fin m → Pulse) (j : Fin (size m)) : Pulse :=
  let u := (Fintype.equivFin (Fin m × Axes)).symm j
  (P u.1).permute u.2

theorem orbit_mem (P : Fin m → Pulse) (i : Fin m) (r : Axes) :
    ∃ j, orbit P j = (P i).permute r :=
  ⟨Fintype.equivFin (Fin m × Axes) (i,r),by simp [orbit]⟩

theorem orbit_closed (P : Fin m → Pulse) (j : Fin (size m)) (r : Axes) :
    ∃ k, orbit P k = (orbit P j).permute r := by
  let u := (Fintype.equivFin (Fin m × Axes)).symm j
  rw [show orbit P j = (P u.1).permute u.2 from rfl,permute_twice]
  exact orbit_mem _ _ _

theorem orbit_fixed_limit (P : Fin m → Pulse) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ j y, |‖(orbit P j).fixed w y‖-1| < ε :=
  eventually_all.mpr fun j => (orbit P j).fixed_limit hε

end Critical.Shield.Pulse
