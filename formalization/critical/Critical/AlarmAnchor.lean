import FixedMass.PhysicalCoarseMeshVariance
import FixedMass.PhysicalCoarseCovarianceRates

/-! Extension of FixedMass.PhysicalCovarianceAnchor to a screened
operator on an arbitrary sample space. Only the two-point cumulant
needs to be stationary. No independence of the masks is used here. -/

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Classical Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem integral_four_endpoints_anchor (F : (Fin 4 → UnitTorus) → ℂ) (hF : Integrable F) :
    (∫ y, F y) = ∫ x : UnitTorus, ∫ z : Fin 3 → UnitTorus,
      F (fun j ↦ x + Fin.cons (α := fun _ ↦ UnitTorus) 0 z j) := by
  let e : (Fin 4 → UnitTorus) ≃ᵐ (UnitTorus × (Fin 3 → UnitTorus)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ UnitTorus) 0
  have he : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ UnitTorus) 0).symm
  have heq (q : UnitTorus × (Fin 3 → UnitTorus)) : e.symm q = Fin.cons (α := fun _ ↦ UnitTorus) q.1 q.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
  have hI : Integrable (fun q ↦ F (e.symm q)) := (he.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  calc
    _ = ∫ q, F (e.symm q) := (he.integral_comp' F).symm
    _ = ∫ x : UnitTorus, ∫ z : Fin 3 → UnitTorus, F (Fin.cons x z) := by
      change (∫ q, F (e.symm q) ∂(volume : Measure UnitTorus).prod (volume : Measure (Fin 3 → UnitTorus))) = _
      rw [integral_prod _ hI]
      simp only [heq]
    _ = _ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      let a : Fin 3 → UnitTorus := fun _ ↦ x
      let s := MeasurableEquiv.addLeft a
      have hs : MeasurePreserving s := volume_preserving_pi (fun j ↦ measurePreserving_add_left volume (a j))
      have h := (hs.integral_comp' (fun z : Fin 3 → UnitTorus ↦ F (Fin.cons x z))).symm
      refine h.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
      change F (Fin.cons x (s z)) = F (fun j ↦ x + Fin.cons (α := fun _ ↦ UnitTorus) 0 z j)
      apply congrArg F
      funext j
      refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [s,a]

variable {Z : Type} [MeasurableSpace Z] {t : ℝ}

structure Kernel (μ : Measure Z) (V : Z → UnitTorusOperator) (ht : 0 < t) where
  meas : ∀ f, Measurable (fun z => V z f)
  b : ℝ
  pos : 0 ≤ b
  bound : ∀ᵐ ω ∂μ, ∀ z, ‖physicalHeatSmoothedKernel ht (V ω) z‖ ≤ b
  real : ∀ᵐ ω ∂μ, ∀ z, ((physicalHeatSmoothedKernel ht (V ω) z).re : ℂ) =
    physicalHeatSmoothedKernel ht (V ω) z
  stationary : ∀ x : UnitTorus, ∀ y : Fin 2 × Bool → UnitTorus,
    physicalHeatCumulant μ ht (fun _ : Fin 2 => V) ((x + ·) ∘ y) =
      physicalHeatCumulant μ ht (fun _ : Fin 2 => V) y

namespace Kernel
variable {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator} {ht : 0 < t} (k : Kernel μ V ht)

def relative (_ : Kernel μ V ht) := physicalRelativeCumulant μ ht (fun _ => V) coarseCovarianceOrder
def cost (d : Kernel μ V ht) := cumulantWeightSum (Fin 2) * d.b^2

omit [IsProbabilityMeasure μ] in
theorem cost_nonneg : 0 ≤ k.cost := mul_nonneg (cumulantWeightSum_nonneg _) (sq_nonneg _)

theorem bound_all (z : Fin 2 × Bool → UnitTorus) :
    ‖physicalHeatCumulant μ ht (fun _ : Fin 2 => V) z‖ ≤ k.cost := by
  let Y (j : Fin 2) (p : Z) :=
    physicalHeatSmoothedKernel ht (V p) (z (j,false), z (j,true))
  have hY (j : Fin 2) : Measurable (Y j) := by
    change Measurable (fun p ↦ innerSL ℂ (physicalHeatVector ht (z (j,false)))
      (V p (physicalHeatVector ht (z (j,true)))))
    exact (innerSL ℂ (physicalHeatVector ht (z (j,false)))).measurable.comp (k.meas _)
  have hLp (j : Fin 2) : eLpNorm (Y j) 2 μ ≤ ENNReal.ofReal k.b := by
    have hB : ∀ᵐ w ∂μ, ‖Y j w‖ ≤ k.b := k.bound.mono fun _ hw => hw _
    simpa only [measure_univ,ENNReal.one_rpow,one_mul] using (eLpNorm_le_of_ae_bound (p := 2) hB)
  have h := norm_uvOrderedCumulant_le_of_slotLpBounds Y hY (fun _ => k.b) (fun _ => k.pos)
    (by simpa using hLp)
  simpa only [physicalHeatCumulant,Y,cost,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

theorem bounded (z : Fin 3 → UnitTorus) : ‖k.relative z‖ ≤ k.cost :=
  k.bound_all (Fin.cons 0 z ∘ coarseCovarianceOrder)

theorem measurable : Measurable k.relative :=
  measurable_physicalRelativeCumulant μ ht _ _ (fun _ => k.meas)

set_option maxHeartbeats 1500000 in
theorem anchor (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (hS : MeasurableSet S) :
    (ProbabilityTheory.variance (physicalFullKernelCellPairing ht V ψ S) μ : ℂ) =
      ∫ x : UnitTorus, ∫ z : Fin 3 → UnitTorus,
        (anchoredCoarseCovarianceTest ψ S x z : ℂ) * k.relative z := by
  let Cov := k.relative
  let ν : Measure UnitTorus := volume
  let η := ν.prod ν
  let H := S ×ˢ (univ : Set UnitTorus)
  have hH : MeasurableSet H := hS.prod MeasurableSet.univ
  let Cf := physicalHeatCumulant μ ht (fun _ : Fin 2 ↦ V)
  have hCf : Measurable Cf := measurable_physicalHeatCumulant μ ht _ (fun _ ↦ k.meas)
  let D := k.cost
  have hCfBound (z : Fin 2 × Bool → UnitTorus) : ‖Cf z‖ ≤ D := k.bound_all z
  let D' := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × Bool ↦ UnitTorus) coarseCovarianceOrder.symm
  have hD' := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × Bool ↦ UnitTorus) coarseCovarianceOrder.symm
  let t (y : Fin 4 → UnitTorus) := ((y 0,y 1),(y 2,y 3))
  let E := taggedCovarianceEndpointArrayEquiv4 (L := 1)
  have hE : MeasurePreserving E (η.prod η) volume := taggedCovarianceEndpointArrayEquiv4_measurePreserving
  let J := D'.trans E.symm
  have hJ : MeasurePreserving J volume (η.prod η) := (hE.symm E).comp hD'
  have hJt (y : Fin 4 → UnitTorus) : J y = t y := by rfl
  have hDAt (y : Fin 4 → UnitTorus) (i : Fin 2 × Bool) : D' y i = y (coarseCovarianceOrder i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 × Bool ↦ UnitTorus)
      coarseCovarianceOrder.symm y (coarseCovarianceOrder i)
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using h
  have hSample (y : Fin 4 → UnitTorus) :
      kernelTwoPointCumulant μ (fun z p ↦ physicalHeatSmoothedKernel ht (V p) z) (J y) = Cf (D' y) := by
    dsimp only [Cf,kernelTwoPointCumulant,physicalHeatCumulant]
    apply congrArg (uvOrderedCumulant μ)
    funext j p
    rw [hJt]
    fin_cases j <;> rfl
  let F (z : (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)) :=
    (ψ z.1 : ℂ) * (ψ z.2 : ℂ) * kernelTwoPointCumulant μ (fun z p ↦ physicalHeatSmoothedKernel ht (V p) z) z
  let G (y : Fin 4 → UnitTorus) : ℂ := (H ×ˢ H).indicator F (J y)
  have hG : Measurable G := by
    have hEq : G = (J ⁻¹' (H ×ˢ H)).indicator (fun y ↦ (ψ (J y).1 : ℂ) * (ψ (J y).2 : ℂ) * Cf (D' y)) := by
      funext y
      by_cases h : J y ∈ H ×ˢ H <;> simp [G,F,h,indicator_of_mem,indicator_of_not_mem,hSample]
    rw [hEq]
    have hψ := Complex.continuous_ofReal.measurable.comp ψ.continuous.measurable
    exact (((hψ.comp (measurable_fst.comp J.measurable)).mul (hψ.comp (measurable_snd.comp J.measurable))).mul
      (hCf.comp D'.measurable)).indicator ((hH.prod hH).preimage J.measurable)
  have hGI : Integrable G := (integrable_const (‖ψ‖^2 * D)).mono' hG.aestronglyMeasurable (.of_forall fun y ↦ by
    have hD : 0 ≤ D := k.cost_nonneg
    by_cases h : J y ∈ H ×ˢ H
    · dsimp only [G]
      rw [indicator_of_mem h]
      simp only [F,hSample,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hTest : |ψ (J y).1| * |ψ (J y).2| ≤ ‖ψ‖^2 := by
        rw [pow_two]
        exact mul_le_mul (ψ.norm_coe_le_norm (J y).1) (ψ.norm_coe_le_norm (J y).2) (abs_nonneg _) (norm_nonneg _)
      exact mul_le_mul hTest (hCfBound (D' y)) (norm_nonneg _) (sq_nonneg _)
    · simpa only [G,indicator_of_not_mem h,norm_zero] using mul_nonneg (sq_nonneg ‖ψ‖) hD)
  have hSta (x : UnitTorus) (y : Fin 2 × Bool → UnitTorus) : Cf ((x + ·) ∘ y) = Cf y :=
    k.stationary x y
  have hAt (x : UnitTorus) (z : Fin 3 → UnitTorus) :
      G (fun j ↦ x + Fin.cons (α := fun _ ↦ UnitTorus) 0 z j) = (anchoredCoarseCovarianceTest ψ S x z : ℂ) * Cov z := by
    let y : Fin 4 → UnitTorus := fun j ↦ x + Fin.cons (α := fun _ ↦ UnitTorus) 0 z j
    have hT : J y = ((x,x+z 0),(x+z 1,x+z 2)) := by
      rw [hJt]
      simp only [t,y,Fin.cons_zero,add_zero, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        show (2 : Fin 4) = (1 : Fin 3).succ from rfl,show (3 : Fin 4) = (2 : Fin 3).succ from rfl,Fin.cons_succ]
    have hCoord : D' y = (x + ·) ∘ (Fin.cons 0 z ∘ coarseCovarianceOrder) := by
      funext i
      rw [hDAt]
      rfl
    have hCfEq : Cf (D' y) = Cov z := by
      rw [hCoord]
      exact hSta x (Fin.cons 0 z ∘ coarseCovarianceOrder)
    change (H ×ˢ H).indicator F (J y) = _
    by_cases h : x ∈ S ∧ x+z 1 ∈ S
    · have hJmem : J y ∈ H ×ˢ H := by
        rw [hT]
        exact ⟨⟨h.1,mem_univ _⟩,⟨h.2,mem_univ _⟩⟩
      rw [indicator_of_mem hJmem]
      dsimp only [F]
      rw [hSample,hCfEq,hT]
      simp only [anchoredCoarseCovarianceTest,if_pos h,Complex.ofReal_mul]
    · have hJmem : J y ∉ H ×ˢ H := by
        rw [hT]
        exact fun h' ↦ h ⟨h'.1.1,h'.2.1⟩
      simp only [indicator_of_not_mem hJmem,anchoredCoarseCovarianceTest,if_neg h,Complex.ofReal_zero,zero_mul]
  calc
    _ = ∫ z, F z ∂(η.restrict H).prod (η.restrict H) :=
      variance_integral_kernel_eq_tested_cumulant μ (η.restrict H)
        (fun z p => physicalHeatSmoothedKernel ht (V p) z)
        (measurable_physicalHeatKernelField ht V k.meas)
        ψ ψ.continuous.measurable (norm_nonneg ψ) (fun z => ψ.norm_coe_le_norm z) k.bound k.real
    _ = ∫ z, (H ×ˢ H).indicator F z ∂η.prod η := by rw [Measure.prod_restrict,integral_indicator (hH.prod hH)]
    _ = ∫ y, G y := (hJ.integral_comp' _).symm
    _ = _ := by rw [integral_four_endpoints_anchor G hGI]; simp only [hAt,Cov]


end Kernel
end Critical.Shield.Alarm

