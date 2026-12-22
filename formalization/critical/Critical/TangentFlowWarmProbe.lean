import Critical.TangentFlowWarmTest
import Critical.TangentFlowWarmMark
import FixedMass.PhysicalHeatCumulant


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)

local notation "Op" => UnitTorusOperator
variable {s : ℝ}

def smoothing (hs : 0 < s) : Op →L[ℂ] Fiber := by
  let L : Op →ₗ[ℂ] Fiber :=
    { toFun := fun V => ⟨physicalHeatSmoothedKernel hs V,
        continuous_physicalHeatSmoothedKernel hs V⟩
      map_add' := fun V W => by
        ext1 z
        simp only [ContinuousMap.coe_mk,ContinuousMap.add_apply,physicalHeatSmoothedKernel,
          ContinuousLinearMap.add_apply,inner_add_right]
      map_smul' := fun c V => by
        ext1 z
        simp only [ContinuousMap.coe_mk,ContinuousMap.smul_apply,physicalHeatSmoothedKernel,
          ContinuousLinearMap.smul_apply,smul_eq_mul,inner_smul_right,RingHom.id_apply] }
  let C := (exists_norm_physicalHeatSmoothedKernel_le hs).choose
  have hC : 0 ≤ C := (exists_norm_physicalHeatSmoothedKernel_le hs).choose_spec.1
  have h := (exists_norm_physicalHeatSmoothedKernel_le hs).choose_spec.2
  exact L.mkContinuous C fun V => (ContinuousMap.norm_le _ (by positivity)).mpr (h V)

theorem smoothing_read (hs : 0 < s) (V : Op) (i j : I) :
    tap i j (smoothing (show 0 < s/32 by positivity) V) = kernel hs V i j := rfl

variable {X Y : Tap → Slot Ω} {F : Set Ω} {p : ℝ≥0∞}

theorem KernelRow.evaluate {U : Tap → Random Ω}
    (h : KernelRow (E:=Fiber) μ p U) (l : Tap) : MemLp (U l) p μ := by
  obtain ⟨x,hx,he⟩ := h
  rw [funext (he l)]
  exact l.comp_memLp' hx

theorem Line.evaluate (h : Line (E:=Fiber) μ X) (l : Tap) : Admissible μ (X l) :=
  ⟨h.top.evaluate l,memLp_one_iff_integrable.mp (h.one.evaluate l)⟩

theorem Line.gap (h : Line (E:=Fiber) μ X) (k : Line (E:=Fiber) μ Y)
    (hf : MeasurableSet F) : Line (E:=Fiber) μ (fun l : Tap => commonGap F (X l) (Y l)) := by
  obtain ⟨x,hx,he⟩ := h.top
  obtain ⟨y,hy,hg⟩ := k.top
  obtain ⟨xd,hxd,hed⟩ := h.one
  obtain ⟨yd,hyd,hgd⟩ := k.one
  refine ⟨⟨x-y,hx.sub hy,fun l z => ?_⟩,
    ⟨F.indicator (xd-yd),(hxd.sub hyd).indicator hf,fun l z => ?_⟩⟩
  · change (X l).value z - (Y l).value z = l (x z - y z)
    exact (congrArg₂ (· - ·) (he l z) (hg l z)).trans (map_sub l _ _).symm
  change F.indicator ((X l).tangent - (Y l).tangent) z = l (F.indicator (xd-yd) z)
  by_cases hz : z ∈ F
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,Pi.sub_apply,Pi.sub_apply,map_sub]
    exact congrArg₂ (· - ·) (hed l z) (hgd l z)
  rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,map_zero]

end Warm

end Critical.Tangent.Cubic
