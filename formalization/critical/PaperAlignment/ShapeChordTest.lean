import PaperAlignment.ShapeSegment

/-! The three white-noise probes use one periodization stencil. The
identity below applies at every positive smoothing scale. -/
noncomputable section
namespace Critical.Shape
open Filter MeasureTheory Set PAM4D FixedMass TwoLoop.Return.FinitePart
open scoped Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000
variable (φ ψ : UnitTorusMollifier) {ε h : ℝ} (hε : 0 < ε) (hh : h ∈ Icc (0:ℝ) 1)

def shapeProbe (x : UnitTorus) : RealTorusL2 :=
  microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable
    φ.support φ.bounded x

def shapeKernel (x : UnitTorus) : ℝ :=
  torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x

include hε in
private theorem common_stencil {R : ℝ} (hR : φ.radius ≤ R) (x : UnitTorus) :
    (shapeKernel φ (ε:=ε) x : ℂ) = ∑ i ∈ mollifierStencil 4 (ε*R),
      (realMollifierDilation4 ε φ.φ (torusRepresentative4 1 x + gridPoint 1 i) : ℂ) := by
  have hx : torusRepresentative4 1 x ∈ periodCell 1 := by
    rw [periodCell_eq_pi zero_lt_one]
    exact mem_pi.mpr fun i _ => by
      simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco 1 0 (x i)).2
  rw [shapeKernel,torusRealMollifier_cast,torusPeriodizedMollifier]
  have hr := mul_nonneg hε.le (φ.radius_nonneg.trans hR)
  refine mollifierPeriodize_eq_stencil le_rfl hr _ (fun y hy => ?_) hx
  rw [realMollifierDilation4_support hε φ.support y
    ((mul_le_mul_of_nonneg_left hR hε.le).trans_lt hy),Complex.ofReal_zero]

include hε in
theorem kernel_segment (x : UnitTorus) :
    shapeKernel (segment φ ψ h hh) (ε:=ε) x =
      (1-h)*shapeKernel φ (ε:=ε) x + h*shapeKernel ψ (ε:=ε) x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,
    common_stencil _ hε (le_refl (max φ.radius ψ.radius)),
    common_stencil φ hε (le_max_left _ ψ.radius),common_stencil ψ hε (le_max_right φ.radius _),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [realMollifierDilation4,TwoLoop.Return.FinitePart.segment,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem probe_segment (x : UnitTorus) :
    shapeProbe (segment φ ψ h hh) hε x =
      (1-h) • shapeProbe φ hε x + h • shapeProbe ψ hε x := by
  have hc (ρ : UnitTorusMollifier) : ⇑(shapeProbe ρ hε x) =ᵐ[volume]
      (fun z => shapeKernel ρ (ε:=ε) (x-z)) :=
    microscopicNoiseTest_coe hε ρ.radius_nonneg ρ.smooth.continuous.measurable
      ρ.support ρ.bounded x
  apply Lp.ext
  filter_upwards [Lp.coeFn_add ((1-h) • shapeProbe φ hε x) (h • shapeProbe ψ hε x),
    Lp.coeFn_smul (1-h) (shapeProbe φ hε x),Lp.coeFn_smul h (shapeProbe ψ hε x),
    hc (segment φ ψ h hh),hc φ,hc ψ] with z h₀ h₁ h₂ h₃ h₄ h₅
  simp only [h₀,h₁,h₂,h₃,h₄,h₅,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  exact kernel_segment φ ψ hε hh (x-z)

end Critical.Shape
end