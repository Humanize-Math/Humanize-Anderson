import PaperAlignment.CommonPhiConePair
import Critical.DecayUniform

noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiConeMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

open private reflected from Critical.MaskHeatMoment
private abbrev μ : Measure UnitTorus := volume

variable {ψ : C(UnitTorus,ℝ)} {k w : ℝ}

theorem cone_mask (hs : Decay.Gauge ψ k) (hw : 4*k*w ≤ 1) (hG : matrixCube G (1/8)) (hσ : 0 < σ)
    {K : UnitTorus × UnitTorus → ℂ} (hk : Measurable K)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ profile G σ (z.2-z.1)) (m : C(UnitTorus, ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    (hu' : ∀ z, w/2 ≤ dist z.1 z.2 → K z = 0) :
    Decay.Cost ((boundedIntegralKernelOperator hk hb hK).adjoint * Screen.multiplication m *
      boundedIntegralKernelOperator hk hb hK) ψ (8*k^2*(Real.exp 1*(64*σ))) := by
  let J := fun z : UnitTorus × UnitTorus => conj (K z.swap)
  have hj : Measurable J := Complex.continuous_conj.measurable.comp (hk.comp measurable_swap)
  have hJ (z) : ‖J z‖ ≤ B := by unfold J; rw [Complex.norm_conj]; exact hK _
  have hv (z) : ‖J z‖ ≤ profile G σ (z.1-z.2) := by
    unfold J
    rw [Complex.norm_conj]
    exact hu _
  let g : C(UnitTorus, ℂ) := ⟨fun x => (m x : ℂ),Complex.continuous_ofReal.comp m.continuous⟩
  have hg (z : UnitTorus × UnitTorus) : ‖J z * g z.2‖ ≤ ‖J z‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    change ‖(m z.2 : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg (hm _).1]
    exact (hm _).2
  have hW (f : UnitTorusL2) :
      (⇑(Screen.multiplication m f)) =ᵐ[μ] fun x => g x * f x :=
    torusMultiplication_coe g f
  rw [reflected hk hb hK hj hJ (fun _ => rfl),
    boundedIntegralKernelOperator_mul_pointwise hj hb hb hJ g.continuous.measurable
      (Screen.multiplication m) hW (fun z => (hg z).trans (hJ z))]
  refine cone_pair hs hw hG hσ _ hk hb _ hK (fun z => (hg z).trans (hv z)) hu ?_ hu'
  intro z hz
  change conj (K z.swap) * g z.2 = 0
  rw [hu' z.swap (by rw [Prod.fst_swap,Prod.snd_swap,dist_comm]; exact hz),map_zero,zero_mul]


def coneFee := 8*Real.exp 1

theorem cone_correction (hG : matrixCube G (1/8)) {M : ℝ} (hM : 0 ≤ M)
    (ht : 0 < t) (hn : 0 < n) (hw : Real.sqrt t ≤ w)
    (m : C(UnitTorus, ℝ)) (hb : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) :
    Decay.Prepared (Screen.correction M t (operator hG ht hn) (Screen.multiplication m))
      w (coneFee*(64*M/n^2)) := by
  intro ψ k hs hl
  have he (z) : ‖kernel G t n z‖ ≤ profile G (t/n^2) (z.2-z.1) := by
    rw [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (radial_range _ _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (radial_range _ _).2
  have hz (z : UnitTorus × UnitTorus) (hu : w/2 ≤ dist z.1 z.2) : kernel G t n z = 0 := by
    have hu' : Real.sqrt t/10 ≤ dist (z.2-z.1) 0 := by
      rw [dist_zero_right,←dist_eq_norm,dist_comm]
      linarith only [Real.sqrt_nonneg t,hw,hu]
    rw [kernel,radial_support ht _ hu',Complex.ofReal_zero,mul_zero]
  have h := cone_mask hs hl hG (heatTime ht hn) (kernel_continuous hG ht hn).measurable
    (tsum_nonneg fun k => norm_nonneg (symbol G (t/n^2) k)) (kernel_bound hG ht hn) he m hb hz
  have h' := h.scale (div_nonneg hM ht.le)
  rw [show M/t*(8*k^2*(Real.exp 1*(64*(t/n^2)))) = k^2*(coneFee*(64*M/n^2)) by
    unfold coneFee
    field_simp
    <;> ring] at h'
  rw [realization]
  exact h'

end Critical.Shield.Prescribed.Phi
