import Critical.TangentThermalRestore
import Critical.TangentFlowWarmMeshMean

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
open TwoLoop.Return.Difference.Fourth (even)
set_option maxHeartbeats 260000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Tap → Slot Ω} {Y Z : Channels Ω} {s : ℝ}

theorem paired_switch (hu : Line μ U) (hv : Line μ V) :
    paired μ (bands (switch Set.univ U V)) = paired μ (bands V) - paired μ (bands U) := by
  rw [paired,paired,paired,← map_sub]
  refine congrArg even (funext fun k => ?_)
  let l := tap k k
  have ha := memLp_one_iff_integrable.mp (hu.one.evaluate l)
  have hb := memLp_one_iff_integrable.mp (hv.one.evaluate l)
  change (avg μ (Set.univ.indicator ((V l).tangent - (U l).tangent))).re =
    (avg μ (V l).tangent).re - (avg μ (U l).tangent).re
  simp only [Set.indicator_univ,avg,Pi.sub_def]
  rw [integral_sub hb ha,Complex.sub_re]

theorem switch_matrix [IsFiniteMeasure μ] (hu : Line μ U) (hv : Line μ V)
    (hy : bands U = slots s Y) (hz : bands V = slots s Z) (hs : 0 < s) (ht : s ≤ 1) :
    ‖Match.project (paired μ Z - paired μ Y)‖ ≤
      4000257 * (20480*(2048*amount μ (switch Set.univ U V) s)) := by
  have hw : Line μ (switch Set.univ U V) := hv.gap hu MeasurableSet.univ
  have he := ((density_mean hw (le_refl (amount μ (switch Set.univ U V) s))).stencil hs).variation
  change Variation (paired μ (bands (switch Set.univ U V))) s s _ at he
  rw [paired_switch hu hv,hz,hy,smooth_slots,smooth_slots] at he
  have ht' : smooth s (paired μ Z - paired μ Y) =
      smooth s (paired μ Z) - smooth s (paired μ Y) := by
    funext k
    simp only [smooth,Pi.sub_apply,mul_sub]
  rw [← ht'] at he
  exact (restore_thermal he hs ht).matrix

end Critical.Tangent.Cubic.Warm
