import Critical.StayMaximum
import Critical.TangentFlowWarmDuoMeasure


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

/-- Composition of the rank-one Gaussian increments, on the torus itself. -/
theorem character_read (k : I) (x : UnitTorus) :
    χ k x = conj (torusOperatorModeFn 1 k x) := by
  simpa [phase,torusOperatorModeFn] using (phase_diag (x,0) k).symm

namespace Gaussian
private def dot (v : Coordinates 4) (k : Grid 4) :=
  ∑ j, periodicFrequency 1 k j * v j

private def along (v : Coordinates 4) (r : ℝ) : UnitTorus :=
  torusProjection4 1 (r • v)

private theorem phase (v : Coordinates 4) (k : Grid 4) (r : ℝ) :
    conj (torusOperatorModeFn 1 k (along v r)) =
      Complex.exp (((-dot v k:ℝ):ℂ) * (r:ℂ) * Complex.I) := by
  simp only [dot,along,torusOperatorModeFn,torusProjection4,inv_one,one_pow,
    Complex.ofReal_one,one_mul,map_prod,← Finset.sum_neg_distrib,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply,← Complex.exp_conj]
  congr 1
  simp only [periodicFrequency,gridPoint,div_one,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_neg,
    map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_intCast]
  ring

private theorem gaussian_phase (t : ℝ) (ht : 0 ≤ t) (v : Coordinates 4) (k : Grid 4) :
    (∫ r, conj (torusOperatorModeFn 1 k (along v r))
      ∂gaussianReal 0 ⟨2*t,by positivity⟩) =
      (freeHeatSymbol t ((dot v k)^2) : ℂ) := by
  simp_rw [phase]
  rw [← charFun_apply_real,charFun_gaussianReal,freeHeatSymbol,Complex.ofReal_exp]
  congr 1
  simp only [NNReal.coe_mk,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring


private theorem walking {s : ℝ} (hs : 0 ≤ s)
    {α : Type} (v : α → Coordinates 4) (u : Finset α) :
    ∃ Q : Measure UnitTorus, IsProbabilityMeasure Q ∧
      ∀ k, (∫ x, χ k x ∂Q) = (freeHeatSymbol s (∑ i ∈ u, (dot (v i) k)^2) : ℂ) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨Measure.dirac 0,inferInstance,fun k => ?_⟩
    rw [integral_dirac,character_read]
    simp [torusOperatorModeFn,freeHeatSymbol]
  | @insert i u hi ih =>
    obtain ⟨Q,hQ,h⟩ := ih
    let N := gaussianReal 0 (⟨2*s,by positivity⟩ : ℝ≥0)
    let T (p : UnitTorus × ℝ) := p.1 + along (v i) p.2
    have hc : Continuous (along (v i)) := by
      apply continuous_pi
      intro j
      exact (AddCircle.continuous_mk' 1).comp
        ((continuous_apply j).comp (continuous_id.smul continuous_const))
    have hm : Measurable T := (continuous_fst.add (hc.comp continuous_snd)).measurable
    refine ⟨(Q.prod N).map T,isProbabilityMeasure_map hm.aemeasurable,fun k => ?_⟩
    rw [integral_map hm.aemeasurable (char_cont k).aestronglyMeasurable]
    have he (r : ℝ) : χ k (along (v i) r) = conj (torusOperatorModeFn 1 k (along (v i) r)) :=
      character_read k _
    simp only [T,compactTorusCharacter_add,he]
    unfold N
    rw [integral_prod_mul (χ k) (fun r : ℝ => conj (torusOperatorModeFn 1 k (along (v i) r))),
      h,gaussian_phase s hs,Finset.sum_insert hi,← Complex.ofReal_mul]
    simp only [freeHeatSymbol,← Real.exp_add,mul_add,add_comm]
end Gaussian

def rate (G : KineticMatrix) (k : I) := matrixSymbol G k - frequency k/16 - 1

theorem increments {G : KineticMatrix} (hG : matrixCube G (1/8)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ Q : Measure UnitTorus, IsProbabilityMeasure Q ∧
      ∀ k, (∫ x, χ k x ∂Q) = (freeHeatSymbol s (rate G k) : ℂ) := by
  obtain ⟨α,hα,v,hv⟩ := Stay.Source.ranks_remainder (15/128) (by norm_num) G hG
  obtain ⟨Q,hQ,h⟩ := Gaussian.walking hs v Finset.univ
  refine ⟨Q,hQ,fun k => ?_⟩
  rw [h,rate]
  congr 2
  change (∑ i, (∑ j, periodicFrequency 1 k j * v i j)^2) =
    matrixSymbol G k - squareSum (periodicFrequency 1 k)/16 - 1
  linarith only [hv k]

end Warm

end Critical.Tangent.Cubic
