import FixedMass.PhysicalProjectedMeanSource
import FixedMass.PhysicalGeneratorRelativeSmoothing
import FixedMass.PhysicalCumulantClock

/-! Transport of the actual projected mean generator along the
logarithmic clock to a later observation radius. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalProjectedMeanGenerator_atOutput_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ M : ℝ}, 0 ≤ m → ∀ (hr₀ : 0 < r₀) {s T : ℝ}, s < T → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let r := Real.exp s*r₀
      let R := Real.exp T*r₀
      let τ := cutoffTime r₀ s
      let t := α*τ
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (cutoffTime_pos hr₀ T)
      let H := cutoffHeatLog m hr₀ s
      let a := r^2*‖physicalArityFullMass P ht V 1‖
      let Y := physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
      let Z := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
      let y := ordinaryCumulantNorm 1 r (removeCumulantDiagonal t Y)
      let z := ordinaryCumulantNorm 2 r (removeCumulantDiagonal t Z)
      let S (w : Fin 1 → UnitTorus) := ∑ q : Fin 1,
        physicalRelativeCumulant P hT (ordinaryGeneratorSlots V H q) physicalMeanEndpointOrder w
      r ≤ 1 →
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      (∀ w,Y (-w) = Y w) → (∀ w,Z (-w) = Z w) →
      (∀ (q : Fin 1) v x, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H q) ((v+·) ∘ x) =
        physicalHeatCumulant P ht (ordinaryGeneratorSlots V H q) x) →
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2) S) ≤
      C*(z+(a^2+a*y+(r/R)^2*y^2)) := by
  obtain ⟨C,hC,h⟩ := exists_physicalProjectedMeanSource_transport_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r₀ M hm hr₀ s T hsT hM V hV hB r R τ t ht hT H a Y Z y z S hr₁ hSta hYE hZE hGenS
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hrR : r < R := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hsT) hr₀
  let d := α*(R^2-r^2)
  let K := physicalResidualConnector m α τ
  let F (w : Fin 1 → UnitTorus) := meanUpwardRelativeSource Z K w +
    relativeKernelConvolution (relativeKernelConvolution Y (fun u ↦ K (u 0))) Y w
  have hτ : τ = r^2 := cutoffTime_eq_clockRadius_sq r₀ s
  have hTime : d+t = α*cutoffTime r₀ T := by
    dsimp only [d,t]
    rw [hτ,cutoffTime_eq_clockRadius_sq]
    change α*(R^2-r^2)+α*r^2 = α*R^2
    ring
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have hϕ : α < 1 / 2 := by linarith
  have hMeanSta (v : UnitTorus) (w : UnitTorus × UnitTorus) :
      (∫ ω,physicalHeatSmoothedKernel ht (V ω) (v+w.1,v+w.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (V ω) w ∂P := by
    let e (j : Fin 1 × Bool) := if j.2 then w.2 else w.1
    have hh := hSta v e
    unfold physicalHeatCumulant at hh
    simpa only [uvOrderedCumulant_fin_one,Function.comp_apply,e,Bool.false_eq_true,if_false,if_true] using hh
  have hGen := physicalMeanGenerator_relative_eq_upward_add_convolution (m := m) P hr₀ hα hϕ hM s V hV hB hMeanSta
  have hTrans := physicalGenerator_relative_resmooth P ht hd hM physicalMeanEndpointOrder V H hV hB hGenS
  have he {u v : ℝ} (h : u = v) (hu : 0 < u) (hv : 0 < v) :
      (fun z ↦ ∑ i : Fin 1,physicalRelativeCumulant P hu (ordinaryGeneratorSlots V H i) physicalMeanEndpointOrder z) =
        fun z ↦ ∑ i : Fin 1,physicalRelativeCumulant P hv (ordinaryGeneratorSlots V H i) physicalMeanEndpointOrder z := by
    subst v
    rfl
  have hEq : S = compactRelativeSmoothing4 1 d F :=
    (he hTime (add_pos hd ht) hT).symm.trans (hTrans.trans (congrArg (compactRelativeSmoothing4 1 d) hGen))
  rw [hEq]
  let t₀ := mul_pos hα (sq_pos_of_pos hr)
  have hProof : α*r^2 = t := congrArg (α*·) hτ.symm
  have hCumulant {I : Type} [Fintype I] (X : I → Ω → UnitTorusOperator) :
      physicalHeatCumulant P t₀ X = physicalHeatCumulant P ht X :=
    physicalHeatCumulant_eq_of_time_eq P t₀ ht hProof X
  have hSta₀ {I : Type} [Fintype I] (v : UnitTorus) (x : I × Bool → UnitTorus) :
      physicalHeatCumulant P t₀ (fun _ : I ↦ V) ((v+·) ∘ x) =
        physicalHeatCumulant P t₀ (fun _ : I ↦ V) x := by rw [hCumulant]; exact hSta v x
  let E (v : ℝ) (hv : 0 < v) := physicalRelativeCumulant P hv (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
  let G (v : ℝ) (hv : 0 < v) := physicalRelativeCumulant P hv (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
  have hYeq : E (α*r^2) t₀ = Y := by funext w; dsimp only [E,Y,physicalRelativeCumulant]; rw [hCumulant]
  have hZeq : G (α*r^2) t₀ = Z := by funext w; dsimp only [G,Z,physicalRelativeCumulant]; rw [hCumulant]
  have hAeq : physicalArityFullMass P t₀ V 1 = physicalArityFullMass P ht V 1 := by
    unfold physicalArityFullMass
    rw [hCumulant]
  have hh := h P hm hr hrR hr₁ hM V hV hB hSta₀
    (fun w ↦ congrFun hYeq (-w) |>.trans ((hYE w).trans (congrFun hYeq w).symm))
    (fun w ↦ congrFun hZeq (-w) |>.trans ((hZE w).trans (congrFun hZeq w).symm))
  let hBound (σ : ℝ) (hσ : 0 < σ) :=
    let hσ' := mul_pos hα hσ
    let K' := physicalResidualConnector m α σ
    let a' := r^2*‖physicalArityFullMass P hσ' V 1‖
    let F' := E (α*σ) hσ'
    let G' := G (α*σ) hσ'
    let y' := ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*σ) F')
    let z' := ordinaryCumulantNorm 2 r (removeCumulantDiagonal (α*σ) G')
    ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2)
      (compactRelativeSmoothing4 1 d (fun w ↦ meanUpwardRelativeSource G' K' w+
        relativeKernelConvolution (relativeKernelConvolution F' (fun u ↦ K' (u 0))) F' w))) ≤
      C*(z'+(a'^2+a'*y'+(r/R)^2*y'^2))
  have heqBound {u v : ℝ} (h : u = v) (hu : 0 < u) (hv : 0 < v) :
      hBound u hu = hBound v hv := by subst v; rfl
  exact Eq.mp (heqBound hτ.symm (sq_pos_of_pos hr) (cutoffTime_pos hr₀ s)) hh

end FixedMass
