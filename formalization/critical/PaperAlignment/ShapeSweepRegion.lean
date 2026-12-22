import PaperAlignment.ShapeSweep
import PaperAlignment.BoundedMetric

/-! Compactness is needed only for physical states and original laws. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep.Piece
variable {X : Type*} [MetricSpace X] (p : Piece X) (x : X) (b : ℝ)

theorem compact_region (ht : ContinuousOn p.time p.K)
    (hl : ContinuousOn p.law p.K)
    (hc : IsClosed {z | p.travel x z (p.time z - p.time x)}) :
    IsCompact (p.region x b) := by
  let μ := Paper.BL.homeo.symm (p.law x)
  let T : X → ℝ × ℝ := fun z => (p.time z, Paper.BL.ld (p.law x) (p.law z))
  have hT : ContinuousOn T p.K :=
    ht.prodMk ((continuous_const (y := μ) |>.dist continuous_id).comp_continuousOn
      (Paper.BL.homeo.symm.continuous.comp_continuousOn hl))
  have hg := p.compact.inter_right hc
  have hh : IsClosed ((Icc (p.time x) b) ×ˢ (Iic (3*p.e))) := isClosed_Icc.prod isClosed_Iic
  have hclosed := (hT.mono inter_subset_left).preimage_isClosed_of_isClosed hg.isClosed hh
  have hK := hg.of_isClosed_subset hclosed inter_subset_left
  convert hK using 1
  ext z
  simp only [region,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_prod,mem_Icc,mem_Iic,T]
  tauto

end Sweep.Piece
end Critical.Shape
