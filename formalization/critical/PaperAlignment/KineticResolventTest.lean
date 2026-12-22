import PaperAlignment.KineticSpectral

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionImageUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}

def massiveTest (b : Window) (G : KineticMatrix) (u : RareWeakPDETest) :=
  (u.asLp + image G u) + b.t • u.asLp

theorem massive_coeff (b : Window) (u : RareWeakPDETest)
    (hu : tsupport u.value ⊆ rareCenteredOpenCell b.L) (k : Grid 4) :
    zoom b k (massiveTest b G u) = (1 + rate b G k : ℂ) * zoom b k u.asLp := by
  rw [massiveTest,map_add,map_add,map_smul,zoom_image b u hu,rate_eq]
  simp only [Complex.ofReal_add,Complex.real_smul]
  ring

theorem resolvent_test (b : Window) (hg : matrixCube G (1/8)) (u : RareWeakPDETest)
    (hu : tsupport u.value ⊆ rareCenteredOpenCell b.L) :
    spectral b hg coordinate (b.view.adjoint (massiveTest b G u)) = b.view.adjoint u.asLp := by
  apply (torusTranslationIsometry (-b.z)).injective
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Stay.repr_shift,spectral_repr,mul_assoc,← Stay.repr_shift]
  change (((1+rate b G k : ℝ)⁻¹:ℝ) : ℂ) * zoom b k (massiveTest b G u) = zoom b k u.asLp
  have hn : (1+(rate b G k:ℂ)) ≠ 0 := by
    exact_mod_cast (show (1+rate b G k:ℝ) ≠ 0 by have := rate_pos b hg k;positivity)
  rw [massive_coeff b u hu,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,
    inv_mul_cancel_left₀ hn]

theorem image_continuous (u : RareWeakPDETest) :
    Continuous (fun G : KineticMatrix => image G u) := by
  unfold image
  fun_prop

theorem massive_limit {G : ℕ → KineticMatrix} {A : KineticMatrix}
    (hw : Tendsto (fun n => (w n).L) atTop atTop) (hg : Tendsto G atTop (𝓝 A))
    (u : RareWeakPDETest) :
    Tendsto (fun n => massiveTest (w n) (G n) u) atTop (𝓝 (u.asLp + image A u)) := by
  have ht : Tendsto (fun n => (w n).t) atTop (𝓝 0) := by
    simp_rw [← Window.inv_sq]
    exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp hw).inv_tendsto_atTop
  have hp := ((image_continuous u).tendsto A).comp hg
  simpa only [zero_smul,add_zero,Function.comp_def] using
    (tendsto_const_nhds (x := u.asLp) |>.add hp).add (ht.smul (tendsto_const_nhds (x := u.asLp)))

end Transfer
end Critical.Modes.Anisotropic
