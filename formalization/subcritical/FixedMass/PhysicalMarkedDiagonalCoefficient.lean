import FixedMass.PhysicalMarkedDiagonalSource

/-! The two literal diagonal attachments yield the massive factor times
the product of the covariance and marked zero modes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedDiagonalAttachment (m α τ : ℝ) (b j : ℂ)
    (markedFirst attachLeft : Bool) (z : Fin 3 → UnitTorus) : ℂ :=
  let t := α*τ
  let p := compactTorusHeat4 1 t
  let i := physicalMarkedMixedIsolatedEndpoint markedFirst attachLeft
  let x : Fin 4 → UnitTorus := Fin.cons (α := fun _ => UnitTorus) 0 z
  let K := physicalResidualConnector m α τ
  ∫ u : UnitTorus × UnitTorus, K (u.1-u.2)*
    (j*(∫ a,p (x i-a)*p (u.1-a):ℝ))*(b*(∫ a,p (u.2-a)*∏ k ∈ Finset.univ.erase i,p (x k-a):ℝ)) ∂(volume.prod volume)

set_option maxHeartbeats 1700000 in
theorem physicalMarkedDiagonalAttachment_eq_treeDerivative {m α τ : ℝ}
    (hα : 0 < α) (hα' : α < 1/2) (hτ : 0 < τ) (b j : ℂ)
    (markedFirst attachLeft : Bool) (z : Fin 3 → UnitTorus) :
    physicalMarkedDiagonalAttachment m α τ b j markedFirst attachLeft z =
      (Real.exp (-(m*τ)) : ℂ)*(b*j)*
        compactRelativeMeasureSmoothing4 1 (α*τ) (physicalMarkedMixedRawDerivative τ markedFirst attachLeft) (fun _ => 1) z := by
  let t := α*τ
  let p := compactTorusHeat4 1 t
  let i := physicalMarkedMixedIsolatedEndpoint markedFirst attachLeft
  let x : Fin 4 → UnitTorus := Fin.cons (α := fun _ => UnitTorus) 0 z
  let H := compactTorusHeat4 1 (τ-2*t)
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  have ht : 0 < t := mul_pos hα hτ
  have hθ : 0 < τ-2*t := by
    have h := mul_pos (show 0 < 1-2*α by linarith) hτ
    dsimp only [t]
    nlinarith only [h]
  let D (u : UnitTorus × UnitTorus) := H (u.1-u.2)*(∫ a,p (x i-a)*p (u.1-a))*
    (∫ a,p (u.2-a)*∏ k ∈ Finset.univ.erase i,p (x k-a))
  let c : ℂ := (Real.exp (-(m*τ)):ℂ)*(b*j)*(2*τ:ℝ)
  have hK (d : UnitTorus) : physicalResidualConnector m α τ d =
      (Real.exp (-(m*τ)):ℂ)*(2*τ:ℝ)*(H d:ℝ) := by
    have hTime : smoothingResidualTime α τ = τ-2*t := by unfold smoothingResidualTime t; ring
    unfold H physicalResidualConnector
    rw [hTime]
    change ((2*τ*Real.exp (-τ*m):ℝ):ℂ)*((compactTorusHeat4 1 (τ-2*t) d:ℝ):ℂ) = _
    rw [show -τ*m = -(m*τ) by ring]
    push_cast
    ring
  have h := physicalMarkedMixedRawDerivative_eq_diagonal_insertion ht hθ markedFirst attachLeft z
  change _ = (((2*τ)*(∫ u,D u ∂μ):ℝ):ℂ) at h
  rw [h]
  unfold physicalMarkedDiagonalAttachment
  change (∫ u : UnitTorus × UnitTorus, physicalResidualConnector m α τ (u.1-u.2)*
    (j*(∫ a,p (x i-a)*p (u.1-a):ℝ))*(b*(∫ a,p (u.2-a)*∏ k ∈ Finset.univ.erase i,p (x k-a):ℝ)) ∂μ) = _
  calc
    _ = ∫ u,c*(D u:ℂ) ∂μ := integral_congr_ae (.of_forall fun u => by
      rw [hK]
      dsimp only [c,D]
      push_cast
      ring)
    _ = _ := by
      rw [integral_const_mul,integral_complex_ofReal,Complex.ofReal_mul]
      dsimp only [c]
      ring

theorem physicalMarkedDiagonalAttachments_eq_treeDerivative {m α τ : ℝ}
    (hα : 0 < α) (hα' : α < 1/2) (hτ : 0 < τ) (b j : ℂ)
    (markedFirst : Bool) (z : Fin 3 → UnitTorus) :
    physicalMarkedDiagonalAttachment m α τ b j markedFirst false z+
      physicalMarkedDiagonalAttachment m α τ b j markedFirst true z =
      (Real.exp (-(m*τ)) : ℂ)*(b*j)*physicalMarkedMixedTreeFixedHeatDerivative markedFirst (α*τ) τ z := by
  rw [physicalMarkedDiagonalAttachment_eq_treeDerivative hα hα' hτ,
    physicalMarkedDiagonalAttachment_eq_treeDerivative hα hα' hτ,physicalMarkedMixedTreeFixedHeatDerivative,mul_add]

end FixedMass
