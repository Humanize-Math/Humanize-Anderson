import PAM4D.TorusHeatMultiplier
import PAM4D.SpatialProfiles

/-! A pointwise expansion follows from Parseval at half the heat time.
No choice of an almost-everywhere representative of a Fourier series
enters the expansion. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 180000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D
local notation "X" => Coordinates 4
variable {L t : ℝ} {x : X} {k : Grid 4}
open scoped ComplexConjugate InnerProductSpace
variable [Fact (0 < L)]
local notation "Y" => PAMTorus L

local instance : (volume : Measure Y).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

theorem row_mem (ht : 0 < t) (z : Y) :
    MemLp (fun y => (compactTorusHeat4 L t (z-y) : ℂ)) 2 volume := by
  obtain ⟨B,_,hB⟩ := torusHeatKernel_bounded (L := L) ht
  exact MemLp.of_bound ((torusHeatKernel_measurable t).comp
    ((measurable_const (a := z)).prodMk measurable_id)).aestronglyMeasurable B
    (Eventually.of_forall fun y => hB (z,y))

def row (ht : 0 < t) (z : Y) : PhysicalTorusL2 L := (row_mem ht z).toLp _

theorem row_ae (ht : 0 < t) (z : Y) :
    ⇑(row ht z) =ᵐ[volume] fun y => (compactTorusHeat4 L t (z-y) : ℂ) :=
  (row_mem ht z).coeFn_toLp

theorem row_mode (ht : 0 < t) (z : Y) (k : Grid 4) :
    ⟪row ht z,torusOperatorFourierBasis L k⟫_ℂ =
      torusOperatorModeFn L k z * torusHeatSymbol L t k := by
  rw [torusOperatorFourierBasis_apply,L2.inner_def]
  calc
    _ = ∫ y, (compactTorusHeat4 L t (z-y) : ℂ) * torusOperatorModeFn L k y := by
      apply integral_congr_ae
      filter_upwards [row_ae ht z,torusOperatorMode_coe (L := L) k] with y hy hk
      rw [RCLike.inner_apply,hy,hk,Complex.conj_ofReal,mul_comm]
    _ = ∫ y, (compactTorusHeat4 L t y : ℂ) * torusOperatorModeFn L k (z-y) := by
      rw [← integral_sub_left_eq_self (fun y =>
        (compactTorusHeat4 L t y : ℂ) * torusOperatorModeFn L k (z-y)) volume z]
      simp
    _ = _ := by
      simp_rw [torusOperatorModeFn_sub]
      unfold torusHeatSymbol
      rw [← compactTorusHeat4_fourierMultiplier L ht,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

end Critical.TwoLoop.Return
