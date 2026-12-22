import PaperAlignment.KineticMovingPair
import Critical.AlarmCorrectionTests

/-! Second-order term in the moving chart for a variable kinetic matrix. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingPrincipalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


open TestingScale
variable {u : ℕ → UnitTorusDomain}

open Transfer

variable {G : KineticMatrix}

theorem kinetic_test (b : Window) (hg : matrixCube G (1/8)) (k : RareWeakPDETest)
    (hs : tsupport k.value ⊆ rareCenteredOpenCell b.L)
    (q : UnitTorusDomain) (hq : (q:UnitTorusL2) = b.view.adjoint k.asLp) :
    b.t • (matrixHeat G hg).D q = b.view.adjoint (image G k + b.t • k.asLp) := by
  apply (torusTranslationIsometry (-b.z)).injective
  apply (torusOperatorFourierBasis 1).repr.injective
  ext p
  have he : zoom b p (image G k + b.t • k.asLp) = (rate b G p : ℂ)*zoom b p k.asLp := by
    rw [map_add,map_smul,zoom_image b k hs,rate_eq]
    simp only [Complex.ofReal_add,Complex.real_smul]
    ring
  change (torusOperatorFourierBasis 1).repr (torusTranslationIsometry (-b.z)
    ((b.t:ℂ) • (matrixHeat G hg).D q)) p = zoom b p (image G k + b.t • k.asLp)
  rw [he,Stay.repr_shift,map_smul,lp.coeFn_smul,Pi.smul_apply,RealAxis.HeatSymbol.D_repr,hq]
  change _ = (rate b G p : ℂ) * (torusOperatorFourierBasis 1).repr
    (torusTranslationIsometry (-b.z) (b.view.adjoint k.asLp)) p
  rw [Stay.repr_shift,Transfer.rate,Complex.ofReal_mul,smul_eq_mul]
  change ((b.t:ℂ) * ((matrixSymbol G p:ℂ) * _)) * _ = _
  ring

theorem kinetic_continuous (d : TestingScale w) (hn : Tendsto A atTop (𝓝 G))
    (k : RareWeakPDETest) :
    Tendsto (fun n => image (A n) k + (w n).t • k.asLp) atTop (𝓝 (image G k)) := by
  have hp := ((image_continuous k).tendsto G).comp hn
  simpa only [zero_smul,add_zero,Function.comp_def] using
    hp.add (d.vanishing.smul (tendsto_const_nhds (x := k.asLp)))

end Critical.Modes.Anisotropic
