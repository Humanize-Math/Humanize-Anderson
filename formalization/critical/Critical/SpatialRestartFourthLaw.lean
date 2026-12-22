import Critical.SpatialRestartFourthDamp
import FixedMass.PhysicalModeLipschitz
import FixedMass.PhysicalHeatModePairing
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

def phi (μ : Law) (k : Grid 4) :=
  ∫ x, conj (torusOperatorModeFn 1 k x) ∂(μ : Measure UnitTorus)

def plus (μ ρ : Law) : Law :=
  let f (z : UnitTorus × UnitTorus) := z.1+z.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  ⟨((μ : Measure UnitTorus).prod ρ).map f, isProbabilityMeasure_map hf.aemeasurable⟩

theorem phi_plus (μ ρ : Law) (k : Grid 4) :
    phi (plus μ ρ) k = phi μ k * phi ρ k := by
  let f (z : UnitTorus × UnitTorus) := z.1 + z.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  have hc : Continuous (fun x => conj (torusOperatorModeFn 1 k x)) :=
    Complex.continuous_conj.comp (continuous_unitTorusOperatorModeFn _)
  change (∫ x, conj (torusOperatorModeFn 1 k x)
    ∂((μ : Measure UnitTorus).prod ρ).map f) = _
  rw [integral_map hf.aemeasurable hc.aestronglyMeasurable]
  simp_rw [f,torusOperatorModeFn_unit_add,map_mul]
  exact integral_prod_mul (μ := (μ : Measure UnitTorus)) («ν» := (ρ : Measure UnitTorus))
    (fun x => conj (torusOperatorModeFn 1 k x)) (fun x => conj (torusOperatorModeFn 1 k x))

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


private theorem single (v : Coordinates 4) (ht : 0 ≤ t) :
    ∃ μ : Law, ∀ k, phi μ k = (freeHeatSymbol t ((dot v k)^2):ℂ) := by
  let m := gaussianReal 0 (⟨2*t,by positivity⟩:ℝ≥0)
  have hc : Continuous (along v) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun r : ℝ => ((r*v i:ℝ):AddCircle (1:ℝ)))
    exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.mul continuous_const)
  refine ⟨⟨m.map (along v),isProbabilityMeasure_map hc.measurable.aemeasurable⟩,fun k => ?_⟩
  have he : Continuous (fun x => conj (torusOperatorModeFn 1 k x)) :=
    Complex.continuous_conj.comp (continuous_unitTorusOperatorModeFn _)
  exact (integral_map hc.measurable.aemeasurable he.aestronglyMeasurable).trans (gaussian_phase t ht v k)

private theorem gaussian_sum (t : ℝ) (ht : 0 ≤ t) {I : Type} (v : I → Coordinates 4)
    (s : Finset I) : ∃ μ : Law, ∀ k,
      phi μ k = (freeHeatSymbol t (∑ i ∈ s, (dot (v i) k)^2):ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨Measure.dirac 0,inferInstance⟩,fun k => ?_⟩
    change (∫ x, conj (torusOperatorModeFn 1 k x) ∂Measure.dirac (0:UnitTorus)) = _
    simp [torusOperatorModeFn,freeHeatSymbol]
  | @insert i s hi ih =>
    obtain ⟨μ,hμ⟩ := ih
    obtain ⟨ρ,hρ⟩ := single (v i) ht
    refine ⟨plus ρ μ, fun k => ?_⟩
    rw [phi_plus,hρ,hμ,← Complex.ofReal_mul,Finset.sum_insert hi]
    simp only [freeHeatSymbol, Real.exp_add, mul_add]

theorem law_symbol {G : KineticMatrix} (hG : matrixCube G (1/8)) (ht : 0 ≤ t) :
    ∃ p : Heat, p.rate = Real.exp (-t) ∧
      ∀ k, (p.rate:ℂ)*phi p.law k = (freeHeatSymbol t (matrixSymbol G k):ℂ) := by
  obtain ⟨I,hI,v,hv⟩ := Stay.Source.matrix_ranks G hG
  obtain ⟨μ,hμ⟩ := gaussian_sum t ht v Finset.univ
  refine ⟨⟨μ,_,(Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩,rfl,?_⟩
  intro k
  change (Real.exp (-t):ℂ)*phi μ k = _
  rw [hμ,hv]
  simp only [freeHeatSymbol,dot,mul_add,mul_one,Real.exp_add,Complex.ofReal_mul]

end Critical.Shield.Spatial.Quartic
