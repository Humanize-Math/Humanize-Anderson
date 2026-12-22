import Critical.JointHighWeak
import Critical.AlarmChart
import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.RareCenteredPhysicalProbeLimit

/-! The two normalized vectors at a translated physical point are the
centered heat and regularized probes in the expanding Euclidean chart. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point.High

variable {w τ : ℝ} (hw : 0 < w) (hτ : 0 < τ)

def site (w : ℝ) (z : UnitTorus) (x : Coordinates 4) :=
  z + torusProjection4 1 (w • x)

def frame (hw : 0 < w) (z : UnitTorus) :=
  @chart z w⁻¹ ⟨inv_pos.mpr hw⟩

def heat (hw : 0 < w) (hτ : 0 < τ) (u : UnitTorus) :=
  ((w^2:ℝ):ℂ) • physicalHeatVector (mul_pos (sq_pos_of_pos hw) hτ) u

def cutoff (hw : 0 < w) (hτ : 0 < τ) (u : UnitTorus) :=
  ((w^4:ℝ):ℂ) • rarePhysicalCutoffHeatProbe zero_lt_one (sq_pos_of_pos hw)
    (mul_pos (sq_pos_of_pos hw) hτ) u

theorem cutoff_real (u : UnitTorus) :
    unitTorusL2Conjugation (cutoff hw hτ u) = cutoff hw hτ u := by
  rw [cutoff,unitTorusL2Conjugation_smul,Complex.conj_ofReal,
    rarePhysicalCutoffHeatProbe_conjugation_eq]

theorem cutoff_shift (z u : UnitTorus) :
    torusTranslationIsometry z (cutoff hw hτ u) = cutoff hw hτ (z+u) := by
  let K := cutoffGreen 1 (w^2) zero_lt_one (sq_pos_of_pos hw)
  have hk := cutoffGreen_isDomainInverse zero_lt_one (sq_pos_of_pos hw)
  have hi : Injective K := by
    intro f g h
    have hu : (⟨K f,hk.inDomain f⟩ : UnitTorusDomain) = ⟨K g,hk.inDomain g⟩ :=
      Subtype.ext h
    exact (hk.apply_inverse f).symm.trans
      ((congrArg (regularizedFree 1 (w^2) zero_lt_one (sq_pos_of_pos hw)) hu).trans
        (hk.apply_inverse g))
  have hs (f : UnitTorusL2) : K (torusTranslationIsometry z f) =
      torusTranslationIsometry z (K f) := by
    conv_lhs => rw [show K = torusTranslateOperator z K from
      (torusTranslateOperator_cutoffGreen z _ _ _ _).symm]
    change torusTranslationIsometry z (K ((torusTranslationIsometry z).symm
      (torusTranslationIsometry z f))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  apply hi
  rw [hs]
  simp only [cutoff,K,map_smul,cutoffGreen_rarePhysicalCutoffHeatProbe,
    physicalHeatVector_translate]

theorem frame_cutoff (z : UnitTorus) (x : Coordinates 4) :
    frame hw z (cutoff hw hτ (site w z x)) =
    @rareCenteredUnitCutoffProbe w⁻¹ ⟨inv_pos.mpr hw⟩ 1 (w^2) τ zero_lt_one
      (sq_pos_of_pos hw) hτ x := by
  rw [frame,chart_apply,cutoff_shift,site,neg_add_cancel_left]
  simp only [cutoff,rareCenteredUnitCutoffProbe,inv_inv]

theorem frame_heat (z : UnitTorus) (x : Coordinates 4) :
    frame hw z (heat hw hτ (site w z x)) =
    @rareCenteredUnitHeatVector w⁻¹ ⟨inv_pos.mpr hw⟩ τ hτ x := by
  rw [frame,chart_apply,heat,map_smul,physicalHeatVector_translate,site,neg_add_cancel_left]
  simp only [rareCenteredUnitHeatVector,inv_inv]

theorem probe_limit {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hτ : 0 < τ)
    (h : Tendsto w atTop (𝓝 0)) (z : ℕ → UnitTorus) (x : Coordinates 4) :
    ∃ p : Probe τ x,
      Tendsto (fun n => frame (hw n) (z n)
        (cutoff (hw n) hτ (site (w n) (z n) x))) atTop (𝓝 p.P) ∧
      Tendsto (fun n => frame (hw n) (z n)
        (heat (hw n) hτ (site (w n) (z n) x))) atTop (𝓝 p.K) := by
  let L (n : ℕ) := (w n)⁻¹
  have hp (n) : Fact (0 < L n) := ⟨inv_pos.mpr (hw n)⟩
  have hL : Tendsto L atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall hw⟩)
  have hs : Tendsto (fun n => (L n)^2*(w n)^2) atTop (𝓝 1) := by
    simpa only [L,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (hw _).ne')] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
  obtain ⟨P,hP⟩ := exists_tendsto_rareCenteredUnitCutoffProbe L _ (fun _ => τ)
    hp (fun n => sq_pos_of_pos (hw n)) (fun _ => hτ) zero_lt_one zero_lt_one hτ hL
    hs tendsto_const_nhds x
  obtain ⟨K,hK',hK⟩ := exists_tendsto_rareCenteredUnitHeatVector L (fun _ => τ)
    hp (fun _ => hτ) hτ hL tendsto_const_nhds x
  have hh := rareCenteredUnitCutoffProbe_limit_weak_tests L _ (fun _ => τ)
    hp (fun n => sq_pos_of_pos (hw n)) (fun _ => hτ) zero_lt_one zero_lt_one hτ hL
    hs tendsto_const_nhds x P K hP hK hK'
  refine ⟨⟨K,P,hK',hh⟩,?_,?_⟩
  · simp only [frame_cutoff]; exact hP
  · simp only [frame_heat]; exact hK

end Point.High
end Critical.Shield.Alarm
