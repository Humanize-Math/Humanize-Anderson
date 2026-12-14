import FixedMass.PhysicalPointMeanWeight
import FixedMass.PhysicalMeanGeneratorSpatial
import FixedMass.PhysicalCumulantTransport

/-! The ordinary first relative cumulant is the physical mean, and
its heat transport is the scalar relative convolution. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) pointMeanFinDecEq : DecidableEq (Fin 1) := Classical.decEq _

theorem uvScaledExteriorWeight_single_eq_relative (b : ℝ) (p : ℕ) (z : Fin 1 → UnitTorus) :
    uvScaledExteriorWeight b p z = uvScaledRelativeWeight b p (z 0) := by
  have hD : uvVertexDiameter (Fin.cons (α := fun _ ↦ UnitTorus) 0 z) = dist (z 0) 0 := by
    let f : Fin 2 → UnitTorus := Fin.cons 0 z
    change uvVertexDiameter f = _
    unfold uvVertexDiameter
    apply le_antisymm
    · apply Finset.sup'_le
      rintro ⟨i,j⟩ _
      change dist (f i) (f j) ≤ dist (z 0) 0
      fin_cases i <;> fin_cases j
      · change dist (0:UnitTorus) 0 ≤ dist (z 0) 0
        rw [dist_self]
        exact dist_nonneg
      · change dist (0:UnitTorus) (z 0) ≤ dist (z 0) 0
        exact (dist_comm _ _).le
      · exact le_rfl
      · change dist (z 0) (z 0) ≤ dist (z 0) 0
        rw [dist_self]
        exact dist_nonneg
    · exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ dist (f p.1) (f p.2)) (Finset.mem_univ (1,0))
  rw [uvScaledExteriorWeight,hD,uvScaledRelativeWeight]

theorem ordinaryCumulantNorm_mean_eq_relative_weighted_integral
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (b : ℝ) :
    ordinaryCumulantNorm 1 b (physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder) =
      b^2 * ∫ z : UnitTorus, uvScaledRelativeWeight b 8 z*
        ‖∫ ω, physicalHeatSmoothedKernel ht (V ω) (0,z) ∂P‖ := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ UnitTorus)
  have he : MeasurePreserving e volume volume := measurePreserving_piUnique
    (fun _ : Fin 1 ↦ (volume : Measure UnitTorus))
  unfold ordinaryCumulantNorm scaledCumulantNorm
  rw [show (4:ℤ)-2*(↑(1:ℕ):ℤ)=2 by decide]
  congr 1
  let F (z : UnitTorus) := uvScaledRelativeWeight b 8 z*
    ‖∫ ω, physicalHeatSmoothedKernel ht (V ω) (0,z) ∂P‖
  have hInt : (∫ z : Fin 1 → UnitTorus, uvScaledExteriorWeight b 8 z*
      ‖physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder z‖) =
        ∫ z : Fin 1 → UnitTorus, F (z 0) := by
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by
      change uvScaledExteriorWeight b 8 z*
        ‖physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder z‖ = F (z 0)
      rw [uvScaledExteriorWeight_single_eq_relative]
      have h := @physicalRelativeCumulant_mean_eq_expectedHeatKernel Ω _ P t ht V z
      exact congrArg (fun c : ℂ ↦ uvScaledRelativeWeight b 8 (z 0)*‖c‖) h
  exact hInt.trans (he.integral_comp' F)

set_option maxHeartbeats 1300000 in
theorem integral_physicalHeatMean_eq_relative_convolution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {s t B : ℝ} (hs : 0 < s) (ht : 0 < t) (hB : 0 ≤ B)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (hBound : ∀ ω, ‖V ω‖ ≤ B)
    (hStat : ∀ a x, physicalHeatCumulant P ht (fun _ : Fin 1 ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : Fin 1 ↦ V) x) (y : UnitTorus) :
    (∫ ω, physicalHeatSmoothedKernel (add_pos hs ht) (V ω) (0,y) ∂P) =
      ∫ x : UnitTorus, (compactTorusHeat4 1 (s+s) (y-x):ℂ)*
        (∫ ω, physicalHeatSmoothedKernel ht (V ω) (0,x) ∂P) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ UnitTorus)
  have he : MeasurePreserving e volume volume := measurePreserving_piUnique
    (fun _ : Fin 1 ↦ (volume : Measure UnitTorus))
  let Y : Fin 1 → UnitTorus := fun _ ↦ y
  have h := physicalRelativeCumulant_resmooth P hs ht hB (fun _ : Fin 1 ↦ V)
    (fun _ ↦ hV) (fun _ ↦ hBound) physicalMeanEndpointOrder hStat Y
  have hKernel (z : Fin 1 → UnitTorus) : compactDiagonalProfile4 1 s z =
      compactTorusHeat4 1 (s+s) (z 0) :=
    (congrFun (compactMixedDiagonalProfile4_same 1 s) z).symm.trans
      (compactMixedDiagonalProfile4_single 1 hs hs z)
  let F (x : UnitTorus) := (compactTorusHeat4 1 (s+s) (y-x):ℂ)*
    (∫ ω, physicalHeatSmoothedKernel ht (V ω) (0,x) ∂P)
  refine (@physicalRelativeCumulant_mean_eq_expectedHeatKernel Ω _ P _ (add_pos hs ht) V Y).symm.trans
    (h.trans (?_ : (∫ z : Fin 1 → UnitTorus, (compactDiagonalProfile4 1 s (Y-z):ℂ)*
      physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder z) = ∫ x, F x))
  refine (integral_congr_ae (ae_of_all _ fun z : Fin 1 → UnitTorus ↦ ?_)).trans (he.integral_comp' F)
  rw [hKernel]
  exact congrArg (fun c : ℂ ↦ (compactTorusHeat4 1 (s+s) (y-z 0):ℂ)*c)
    (@physicalRelativeCumulant_mean_eq_expectedHeatKernel Ω _ P t ht V z)

end FixedMass
