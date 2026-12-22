import PaperAlignment.EarlierSplitDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Swap symmetry turns the real dual pairing into an ordinary complex integral. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3200
set_option Elab.async false

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
local notation "L₂" => Lp ℂ 2 μ


local notation "πμ" => μ.prod μ

def symmetry (b : S × S → ℂ) (u : S × S) := (conj (b u) + b u.swap) / 2

theorem symmetry_bound {b : S × S → ℂ} (hb : ∀ u, ‖b u‖ ≤ 1) (u : S × S) :
    ‖symmetry b u‖ ≤ 1 := by
  rw [symmetry,norm_div,show ‖(2:ℂ)‖ = 2 by simp,div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith only [hb u,hb u.swap]

theorem symmetry_integrable {b : S × S → ℂ} (hb : Integrable b πμ) :
    Integrable (symmetry b) πμ := by
  have hc : Integrable (fun u => conj (b u)) πμ :=
    hb.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hb.1)
      (Eventually.of_forall fun x => (Complex.norm_conj _).le)
  exact (hc.add hb.swap).div_const _

def Hermitian (f : S × S → ℂ) := ∀ u, f u.swap = conj (f u)

theorem symmetry_exact {b f : S × S → ℂ} (hb : Integrable b πμ) (h : ∀ u, ‖b u‖ ≤ 1)
    (hf : Integrable f πμ) (he : Hermitian f) :
    (∫ u, symmetry b u * f u ∂πμ) = Complex.ofReal (∫ u, ⟪b u,f u⟫_ℝ ∂πμ) := by
  have h₁ : Integrable (fun u => conj (b u) * f u) πμ :=
    hf.bdd_mul (Complex.continuous_conj.comp_aestronglyMeasurable hb.1)
      ⟨1,fun u => by rw [Complex.norm_conj];exact h u⟩
  have h₂ : Integrable (fun u => b u.swap * f u) πμ := hf.bdd_mul hb.swap.1 ⟨1,fun u => h _⟩
  have hj : (∫ u, ⟪b u,f u⟫_ℝ ∂πμ) = (∫ u, conj (b u)*f u ∂πμ).re := by
    refine Eq.trans ?_ (integral_re h₁)
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by dsimp only;rw [Complex.inner,mul_comm];rfl
  have hh : (∫ u, b u.swap * f u ∂πμ) = conj (∫ u, conj (b u) * f u ∂πμ) := by
    rw [←integral_prod_swap (fun u => b u.swap * f u),←integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by dsimp only; simp only [Prod.swap_swap,he u,map_mul,starRingEnd_self_apply]
  have hw u : symmetry b u * f u = (conj (b u)*f u+b u.swap*f u)/2 := by
    unfold symmetry
    ring
  simp_rw [hw]
  rw [integral_div,integral_add h₁ h₂,hh,hj,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
