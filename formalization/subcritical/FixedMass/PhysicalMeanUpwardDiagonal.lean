import FixedMass.PhysicalHeatConnector
import FixedMass.CumulantWeightedTransport
import PAM4D.SignedPhysicalMean

/-! The covariance diagonal in the ordinary mean equation contracts
exactly onto the one-slot heat diagonal. Its projected source is zero. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalHeatPair_internal_integral {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (a : UnitTorus) :
    (∫ z : UnitTorus × UnitTorus, compactTorusHeat4 1 θ (z.1-z.2) *
        compactTorusHeat4 1 t (z.1-a) * compactTorusHeat4 1 t (z.2-a)
        ∂(volume : Measure UnitTorus).prod volume) =
      compactTorusHeat4 1 (t+(θ+t)) 0 := by
  let P := compactTorusHeat4 1 t
  let K := compactTorusHeat4 1 θ
  let F (z : UnitTorus × UnitTorus) := K (z.1-z.2)*P (z.1-a)*P (z.2-a)
  have hp : Continuous P := uvCompactTorusHeat4_continuous ht
  have hk : Continuous K := uvCompactTorusHeat4_continuous hθ
  have hF : Continuous F := ((hk.comp (continuous_fst.sub continuous_snd)).mul
    (hp.comp (continuous_fst.sub continuous_const))).mul (hp.comp (continuous_snd.sub continuous_const))
  rw [show (fun z : UnitTorus × UnitTorus ↦ compactTorusHeat4 1 θ (z.1-z.2) *
    compactTorusHeat4 1 t (z.1-a) * compactTorusHeat4 1 t (z.2-a)) = F from rfl,
    integral_prod _ (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hInner (u : UnitTorus) : (∫ v, F (u,v)) = P (u-a)*compactTorusHeat4 1 (θ+t) (u-a) := by
    change (∫ v, K (u-v)*P (u-a)*P (v-a)) = _
    calc
      _ = ∫ v, P (u-a)*(K (u-v)*P (v-a)) := integral_congr_ae (.of_forall fun v ↦ by ring)
      _ = _ := by
        rw [integral_const_mul]
        exact congrArg (P (u-a) * ·) (compactTorusHeat4_semigroup 1 hθ ht u a)
  simp_rw [hInner]
  unfold P
  simp_rw [show ∀ u : UnitTorus, compactTorusHeat4 1 t (u-a) = compactTorusHeat4 1 t (a-u) by
    intro u
    rw [← neg_sub,compactTorusHeat4_even]]
  rw [compactTorusHeat4_semigroup 1 ht (add_pos hθ ht),sub_self]

def physicalMeanUpwardDiagonal (m α τ : ℝ) (b : ℂ) (y : Fin 1 → UnitTorus) : ℂ :=
  ∫ z : UnitTorus × UnitTorus, physicalResidualConnector m α τ (z.1-z.2) *
    (b*(compactDiagonalProfile4 1 (α*τ) ![z.1,z.2,y 0] : ℂ)) ∂(volume : Measure UnitTorus).prod volume

set_option maxHeartbeats 1300000 in
theorem physicalMeanUpwardDiagonal_eq {m α τ : ℝ} (hα : 0 < α) (hα' : α < 1/2) (hτ : 0 < τ)
    (b : ℂ) (y : Fin 1 → UnitTorus) :
    physicalMeanUpwardDiagonal m α τ b y =
      (((2*τ*Real.exp (-τ*m)*compactTorusHeat4 1 τ 0 : ℝ) : ℂ)*b) *
        (compactDiagonalProfile4 1 (α*τ) y : ℂ) := by
  let t := α*τ
  let θ := smoothingResidualTime α τ
  let P := compactTorusHeat4 1 t
  let K := compactTorusHeat4 1 θ
  let X := UnitTorus × UnitTorus
  let W (a : UnitTorus) := P a * P (y 0-a)
  let F (z : X × UnitTorus) := W z.2 * (K (z.1.1-z.1.2) * P (z.1.1-z.2) * P (z.1.2-z.2))
  have ht : 0 < t := mul_pos hα hτ
  have hθ : 0 < θ := smoothingResidualTime_pos hα' hτ
  have hp : Continuous P := uvCompactTorusHeat4_continuous ht
  have hk : Continuous K := uvCompactTorusHeat4_continuous hθ
  have hW : Continuous W := hp.mul (hp.comp (continuous_const.sub continuous_id))
  have hFp : Continuous F := (hW.comp continuous_snd).mul
    (((hk.comp ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))).mul
      (hp.comp ((continuous_fst.comp continuous_fst).sub continuous_snd))).mul
      (hp.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)))
  have hFm : Measurable F := (hW.measurable.comp measurable_snd).mul
    (((hk.measurable.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))).mul
      (hp.measurable.comp ((measurable_fst.comp measurable_fst).sub measurable_snd))).mul
      (hp.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  obtain ⟨B,hB⟩ := (isCompact_range hFp.norm).bddAbove
  have hFI : Integrable F (((volume : Measure UnitTorus).prod volume).prod volume) :=
    (integrable_const B).mono' hFm.aestronglyMeasurable (.of_forall fun x ↦ hB (mem_range_self x))
  have hSlice (a : UnitTorus) : (∫ z : X, F (z,a) ∂(volume : Measure UnitTorus).prod volume) = W a * compactTorusHeat4 1 τ 0 := by
    change (∫ z : X, W a*(K (z.1-z.2)*P (z.1-a)*P (z.2-a)) ∂(volume : Measure UnitTorus).prod volume) = _
    rw [integral_const_mul,physicalHeatPair_internal_integral ht hθ]
    rw [show t+(θ+t) = τ by dsimp only [t,θ,smoothingResidualTime]; ring]
  have hOut : (∫ z : X, K (z.1-z.2)*compactDiagonalProfile4 1 t ![z.1,z.2,y 0]
      ∂(volume : Measure UnitTorus).prod volume) =
      compactTorusHeat4 1 τ 0 * compactDiagonalProfile4 1 t y := by
    have hh (z : X) : K (z.1-z.2)*compactDiagonalProfile4 1 t ![z.1,z.2,y 0] =
        ∫ a, F (z,a) := by
      unfold compactDiagonalProfile4
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun a ↦ by
        dsimp only
        rw [Fin.prod_univ_three]
        change K (z.1-z.2)*(P a*(P (z.1-a)*P (z.2-a)*P (y 0-a))) =
          (P a*P (y 0-a))*(K (z.1-z.2)*P (z.1-a)*P (z.2-a))
        ring
    calc
      _ = ∫ z : X, ∫ a,F (z,a) := integral_congr_ae (.of_forall hh)
      _ = ∫ a, ∫ z : X,F (z,a) ∂(volume : Measure UnitTorus).prod volume := integral_integral_swap hFI
      _ = ∫ a, W a * compactTorusHeat4 1 τ 0 := integral_congr_ae (.of_forall hSlice)
      _ = _ := by
        rw [integral_mul_const,mul_comm]
        congr 1
        unfold W compactDiagonalProfile4
        simp only [Fin.prod_univ_one]
        rfl
  let d : ℂ := (2*τ*Real.exp (-τ*m) : ℝ)
  have he (z : X) : physicalResidualConnector m α τ (z.1-z.2) *
      (b*(compactDiagonalProfile4 1 t ![z.1,z.2,y 0] : ℂ)) =
        (d*b)*((K (z.1-z.2)*compactDiagonalProfile4 1 t ![z.1,z.2,y 0] : ℝ) : ℂ) := by
    simp only [physicalResidualConnector,d,θ,K,Complex.ofReal_mul]
    ring
  calc
    physicalMeanUpwardDiagonal m α τ b y =
        ∫ z : X,(d*b)*((K (z.1-z.2)*compactDiagonalProfile4 1 t ![z.1,z.2,y 0] : ℝ) : ℂ)
          ∂(volume : Measure UnitTorus).prod volume := integral_congr_ae (.of_forall he)
    _ = _ := by
      rw [integral_const_mul,integral_complex_ofReal,hOut]
      simp only [d,Complex.ofReal_mul]
      ring

theorem removeCumulantDiagonal_physicalMeanUpwardDiagonal {m α τ : ℝ} (hα : 0 < α)
    (hα' : α < 1/2) (hτ : 0 < τ) (b : ℂ) :
    removeCumulantDiagonal (α*τ) (physicalMeanUpwardDiagonal m α τ b) = 0 := by
  let d : ℂ := (((2*τ*Real.exp (-τ*m)*compactTorusHeat4 1 τ 0 : ℝ) : ℂ)*b)
  let q (y : Fin 1 → UnitTorus) : ℂ := compactDiagonalProfile4 1 (α*τ) y
  have hF : physicalMeanUpwardDiagonal m α τ b = fun y ↦ d*q y :=
    funext (physicalMeanUpwardDiagonal_eq hα hα' hτ b)
  have hq : (∫ y,q y) = 1 := by
    dsimp only [q]
    rw [integral_complex_ofReal, (compactDiagonalProfile4_integrable_mass 1 (mul_pos hα hτ)).2,
      Complex.ofReal_one]
  funext y
  rw [hF,removeCumulantDiagonal,compactDiagonalProjection4,integral_const_mul,hq,mul_one]
  exact sub_self _

end FixedMass

