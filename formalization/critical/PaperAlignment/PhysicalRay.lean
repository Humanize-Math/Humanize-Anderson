import PaperAlignment.RayChart
import PaperAlignment.PivotDecay
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Transform each measurement back to the physical affine line
(L+h,c+h c',q+h q',G+h G',G_a). The anchor stays fixed. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Topology Lifts
set_option maxHeartbeats 410000

abbrev StripPoint := ℝ × Body × Body

def physicalRay (p : StripPoint) (d : Body) (h : ℝ) : StripPoint :=
  (-( -p.1 + h), (p.2.1.1 + h*d.1,
    Real.sqrt (p.2.1.2.1^2 + h*d.2.1), p.2.1.2.2 + h • d.2.2), p.2.2)

def physicalSpeed (g : ℝ) (v : Body) : Body :=
  (-v.1, -2*g*v.2.1, -v.2.2)

theorem physicalRay_zero {p : StripPoint} (hg : 0 < p.2.1.2.1) (d : Body) :
    physicalRay p d 0 = p := by
  simp [physicalRay,Real.sqrt_sq hg.le]

theorem physicalRay_deriv {p : StripPoint} (hg : 0 < p.2.1.2.1) (v : Body) :
    HasDerivAt (physicalRay p (physicalSpeed p.2.1.2.1 v)) (-direction v) 0 := by
  let d := physicalSpeed p.2.1.2.1 v
  have h := hasDerivAt_id' (0:ℝ)
  have hc := (h.mul_const d.1).const_add p.2.1.1
  have hq := (h.mul_const d.2.1).const_add (p.2.1.2.1^2)
  have hg' := hq.sqrt (by simp [hg.ne'])
  have hm := (h.smul_const d.2.2).const_add p.2.1.2.2
  have hl := (h.const_add (-p.1)).neg
  have he : (-2*p.2.1.2.1*v.2.1) / (2*p.2.1.2.1) = -v.2.1 := by
    field_simp
    ring
  simpa only [one_mul,one_smul,zero_mul,add_zero,Real.sqrt_sq hg.le,physicalRay,
    d,physicalSpeed,direction,he,Prod.neg_mk,neg_zero] using
    hl.prodMk ((hc.prodMk (hg'.prodMk hm)).prodMk (hasDerivAt_const (0:ℝ) p.2.2))

theorem physical_pointtest {X : Type*} [PseudoMetricSpace X]
    {F : StripPoint → X} {p : StripPoint} {v : Body} {V : ℝ}
    (hg : 0 < p.2.1.2.1) (hl : NearLip F p) (h : LocalRay F p (direction v) V) :
    Filter.limsup (fun u : ℝ =>
      dist (F (physicalRay p (physicalSpeed p.2.1.2.1 v) u)) (F p) / |u|) (𝓝[≠] 0) ≤ V := by
  have he := physicalRay_zero hg (physicalSpeed p.2.1.2.1 v)
  have hu := LocalRay.curve (F := F) (V := V)
    (by rw [he]; exact h.backward) (by rw [he]; exact hl) (physicalRay_deriv hg v)
  rwa [he] at hu

end Critical.Trajectory
