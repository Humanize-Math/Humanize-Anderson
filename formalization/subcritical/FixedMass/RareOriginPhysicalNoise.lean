import FixedMass.RareMollifiedOriginProfile
import FixedMass.RareGaussianLinear

/-! Identification of the finite bounded-zoom physical noise tests
with their exact Euclidean mollifier translates in the centered cell. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareMollifierDilation_comp (r s : ℝ) (φ : Coordinates 4 → ℝ) :
    realMollifierDilation4 r (realMollifierDilation4 s φ) = realMollifierDilation4 (r*s) φ := by
  funext x
  simp only [realMollifierDilation4,smul_smul,mul_pow,mul_inv_rev,inv_pow]
  rw [mul_comm s⁻¹ r⁻¹]
  ring

def rareOriginNoiseTest (φ : UnitTorusMollifier) {s : ℝ} (hs : 0 < s) (x : Coordinates 4) :
    EuclideanRealL2 := euclideanMollifierNoiseTest
  (realMollifierDilation4_measurable s φ.smooth.continuous.measurable)
  (realMollifierDilation4_support hs φ.support) (realMollifierDilation4_abs_bound hs φ.bounded) x

theorem rareOriginNoiseTest_coe (φ : UnitTorusMollifier) {s : ℝ} (hs : 0 < s) (x : Coordinates 4) :
    ⇑(rareOriginNoiseTest φ hs x) =ᵐ[volume] fun y => realMollifierDilation4 s φ.φ (x-y) :=
  euclideanMollifierNoiseTest_coe _ _ _ _

theorem rareOriginNoiseTest_inner (φ : UnitTorusMollifier) {s : ℝ} (hs : 0 < s)
    (x : Coordinates 4) (u : EuclideanRealL2) :
    ⟪rareOriginNoiseTest φ hs x,u⟫_ℝ = rareMollifiedOriginProfile φ s u x := by
  rw [L2.inner_def]
  refine integral_congr_ae ((rareOriginNoiseTest_coe φ hs x).mono fun y hy => ?_)
  change ⟪rareOriginNoiseTest φ hs x y,u y⟫_ℝ = realMollifierDilation4 s φ.φ (x-y)*u y
  rw [hy,RCLike.inner_apply',RCLike.conj_to_real]

private theorem restrict_centeredTorusL2Embedding (L : ℝ) [Fact (0 < L)] (u : TorusRealL2 L) :
    rareCenteredTorusRestriction L (centeredTorusL2Embedding L u) = u := by
  rw [rareCenteredTorusRestriction_eq_adjoint]
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  have hE : E.adjoint ∘L E = 1 := E.norm_map_iff_adjoint_comp_self.mp
    (centeredTorusL2Embedding L).norm_map
  exact congrArg (fun A : TorusRealL2 L →L[ℝ] TorusRealL2 L => A u) hE

theorem rareOrigin_physical_noise_test (φ : UnitTorusMollifier)
    {r ε : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hε : 0 < ε) [Fact (0 < (1 : ℝ)/r)]
    (x : Coordinates 4) (hx : ‖x‖+(ε/r)*φ.radius < ((1 : ℝ)/r)/2) :
    uvDilationNoiseL2Embedding (L := 1) hr
      (rareCenteredTorusRestriction ((1 : ℝ)/r) (rareOriginNoiseTest φ (div_pos hε hr) x)) =
    r^2 • microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded
      (torusUVDilation 1 r (torusProjection4 ((1 : ℝ)/r) x)) := by
  let s := ε/r
  have hs : 0 < s := div_pos hε hr
  let ψ := realMollifierDilation4 s φ.φ
  have hψ := realMollifierDilation4_measurable s φ.smooth.continuous.measurable
  have hψS := realMollifierDilation4_support hs φ.support
  have hψB := realMollifierDilation4_abs_bound hs φ.bounded
  let L : ℝ := 1/r
  have hL : 1 ≤ L := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hr₁)
  have hR : 0 ≤ s*φ.radius := mul_nonneg hs.le φ.radius_nonneg
  let T := mollifierNoiseTest (torusRealMollifier_measurable hL hR hψ hψS)
    (torusRealMollifier_abs_le hL hR hψS hψB) (torusProjection4 L x)
  have hET : centeredTorusL2Embedding L T = rareOriginNoiseTest φ hs x :=
    centeredTorusL2Embedding_mollifierNoiseTest hL hR hψ hψS hψB x hx
  have hRest : rareCenteredTorusRestriction L (rareOriginNoiseTest φ hs x) = T := by
    rw [← hET,restrict_centeredTorusL2Embedding]
  have hRaw : realMollifierDilation4 r ψ = realMollifierDilation4 ε φ.φ := by
    change realMollifierDilation4 r (realMollifierDilation4 s φ.φ) = _
    rw [rareMollifierDilation_comp]
    rw [show r*s = ε by dsimp [s]; field_simp [hr.ne']]
  have hM : Measurable (torusRealMollifier 1 (realMollifierDilation4 r ψ)) := by
    rw [hRaw]
    exact torusRealMollifier_measurable le_rfl (mul_nonneg hε.le φ.radius_nonneg)
      (realMollifierDilation4_measurable ε φ.smooth.continuous.measurable)
      (realMollifierDilation4_support hε φ.support)
  have hB : ∀ a, |torusRealMollifier 1 (realMollifierDilation4 r ψ) a| ≤
      ((mollifierStencil 4 (ε*φ.radius)).card : ℝ)*(φ.bound/ε^4) := by
    rw [hRaw]
    exact torusRealMollifier_abs_le le_rfl (mul_nonneg hε.le φ.radius_nonneg)
      (realMollifierDilation4_support hε φ.support) (realMollifierDilation4_abs_bound hε φ.bounded)
  have hD := uvDilationNoiseL2Embedding_mollifier (L := 1) hr ψ hM hB
    (torusRealMollifier_measurable hL hR hψ hψS)
    (torusRealMollifier_abs_le hL hR hψS hψB) (torusProjection4 L x)
  let x₀ := torusUVDilation 1 r (torusProjection4 L x)
  have hT : mollifierNoiseTest hM hB x₀ = microscopicNoiseTest hε φ.radius_nonneg
      φ.smooth.continuous.measurable φ.support φ.bounded x₀ := by
    apply Lp.ext
    filter_upwards [mollifierNoiseTest_coeFn hM hB x₀,
      microscopicNoiseTest_coe hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded x₀]
      with y h₁ h₂
    rw [h₁,h₂,hRaw]
  rw [hRest]
  exact hD.trans (congrArg (fun v : RealTorusL2 => r^2 • v) hT)

end FixedMass
