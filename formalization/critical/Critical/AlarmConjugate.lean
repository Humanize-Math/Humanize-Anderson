import Critical.SeedPaint
import FixedMass.PhysicalEffectiveKernelReal

/-! The screened perturbation commutes with complex conjugation
at every partial mask before any almost sure qualification. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

def PreservesReal (T : UnitTorusOperator) : Prop :=
  ∀ f, unitTorusL2Conjugation (T f) = T (unitTorusL2Conjugation f)

namespace PreservesReal
variable {T S : UnitTorusOperator}

theorem add (h : PreservesReal T) (g : PreservesReal S) : PreservesReal (T+S) := by
  intro f
  simp only [ContinuousLinearMap.add_apply,map_add,h f,g f]

theorem adjoint (h : PreservesReal T) : PreservesReal T.adjoint := by
  intro f
  refine ext_inner_left ℂ fun g => ?_
  have hi := unitTorusL2Conjugation_involutive g
  have e := inner_unitTorusL2Conjugation (unitTorusL2Conjugation g) (T.adjoint f)
  rw [hi,ContinuousLinearMap.adjoint_inner_right] at e
  rw [e,ContinuousLinearMap.adjoint_inner_right,← inner_unitTorusL2Conjugation,h,hi]

theorem correction (h : PreservesReal T) (g : PreservesReal S) (M t : ℝ) :
    PreservesReal (Screen.correction M t T S) := by
  intro f
  simp only [Screen.correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    unitTorusL2Conjugation_smul,Complex.conj_ofReal,h.adjoint _,g _,h _]

theorem heat {σ : ℝ} (hσ : 0 < σ) {χ : UnitTorus × UnitTorus → ℝ}
    (hm : Measurable χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) :
    PreservesReal (Screen.CutHeat.operator hσ hm hc) := by
  let T := Screen.CutHeat.operator hσ hm hc
  have he (f : UnitTorusL2) : ∀ᵐ x ∂(volume : Measure UnitTorus),
      T f x = ∫ y, Screen.CutHeat.kernel σ χ (x,y) * f y :=
    boundedIntegralKernelOperator_coe (Screen.CutHeat.kernel_measurable σ hm)
      (torusHeatKernel_bounded (L := 1) hσ).choose_spec.1
      (fun z => (Screen.CutHeat.kernel_norm_le σ hc z).trans
        ((torusHeatKernel_bounded (L := 1) hσ).choose_spec.2 z)) f
  intro f
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (T f),he f,he (unitTorusL2Conjugation f)]
    with x hx hy hz
  change unitTorusL2Conjugation (T f) x = T (unitTorusL2Conjugation f) x
  rw [hx,hy,hz,← integral_conj]
  apply integral_congr_ae
  filter_upwards [unitTorusL2Conjugation_coe f] with y hh
  change conj ((χ (x,y) : ℂ) * (Screen.CutHeat.H σ (x,y) : ℂ) * f y) =
    (χ (x,y) : ℂ) * (Screen.CutHeat.H σ (x,y) : ℂ) * unitTorusL2Conjugation f y
  rw [hh,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]

theorem mask {Z : Type} [MeasurableSpace Z] {n : ℕ} (p : CellsData Z n)
    (x : Cells.Mask n) (ω : Z) : PreservesReal (p.K x ω) := by
  intro f
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (p.K x ω f),p.apply_ae x ω f,
    p.apply_ae x ω (unitTorusL2Conjugation f),unitTorusL2Conjugation_coe f] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  split <;> simp

theorem clip (B s ε c : ℝ) (u : C(UnitTorus,ℂ)) :
    PreservesReal (-initialEffectivePotential B s ε c u) := by
  intro f
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,map_neg]
  unfold initialEffectivePotential
  apply congrArg Neg.neg
  exact unitTorusL2Conjugation_torusMultiplication _ (fun z => by simp [clampedPotential]) f

end PreservesReal

namespace Paint
variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
  (p : Paint Z) (r : Mesh s N τ) {n : ℝ} (hn : 0 < n) (d : Sample Z)

theorem real_change (j : ℕ) (x : Cells.Mask (r.tiles j).n) (ω : Z) :
    PreservesReal (((p.flow r hn).layer d j).U x ω) := by
  let l := (p.flow r hn).layer d j
  exact (PreservesReal.heat l.pos l.measurable l.range).correction
    (PreservesReal.mask (((p.masks r).cell j)) x ω) _ _

theorem real_start (ω : Z) (h : PreservesReal (d.V ω)) (j : ℕ) :
    PreservesReal (((p.flow r hn).layer d j).start.V ω) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.add (p.real_change r hn d j (fun _ => true) ω)

theorem real_sample (ω : Z) (h : PreservesReal (d.V ω)) (j : ℕ)
    (x : Cells.Mask (r.tiles j).n) :
    PreservesReal ((((p.flow r hn).layer d j).sample x).V ω) :=
  (p.real_start r hn d ω h j).add (p.real_change r hn d j x ω)

end Paint
end Critical.Seed

