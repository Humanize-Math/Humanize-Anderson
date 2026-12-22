import Critical.TangentThirdResonance
import Critical.StayStationary


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {D : Type} [MeasurableSpace D] {μ}
local notation "charFn" => torusOperatorModeFn 1
local notation "e" => torusOperatorMode 1

structure Action (μ : Measure Ω) (D : Type) [MeasurableSpace D] where
  read : Ω → D
  shift : UnitTorus → D → D
  meas : Measurable read
  law : ∀ z, MeasurePreserving (shift z) (μ.map read) (μ.map read)

variable {r : Action μ D} {i j k l : I} {X Y : Random Ω}

def Action.Frequency (r : Action μ D) (i j : I) (X : Random Ω) : Prop :=
  ∃ Y : D → ℂ, Measurable Y ∧ X = Y ∘ r.read ∧
    ∀ z x, conj (charFn i z)*Y x = conj (charFn j z)*Y (r.shift z x)

private theorem character_plus (k l : I) (x : UnitTorus) :
    charFn (k+l) x = charFn k x * charFn l x := by
  simp only [torusOperatorModeFn,inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,
    fourier_add,Finset.prod_mul_distrib]

theorem Action.Frequency.mul (h : r.Frequency i j X) (g : r.Frequency k l Y) :
    r.Frequency (i+k) (j+l) (X*Y) := by
  obtain ⟨U,hm,rfl,hu⟩ := h
  obtain ⟨V,hn,rfl,hv⟩ := g
  refine ⟨U*V,hm.mul hn,rfl,fun z x => ?_⟩
  simp only [character_plus,map_mul,Pi.mul_apply]
  rw [mul_mul_mul_comm,hu,hv,mul_mul_mul_comm]

theorem Action.Frequency.vanish (h : r.Frequency i j X) (hij : i ≠ j) : avg μ X = 0 := by
  have hn : ∃ z : UnitTorus, charFn i z ≠ charFn j z := by
    by_contra! hh
    apply hij
    apply (torusOperatorMode_orthonormal 1).linearIndependent.injective
    apply Lp.ext
    filter_upwards [torusOperatorMode_coe (L := 1) i,torusOperatorMode_coe (L := 1) j]
      with z hi hj
    rw [hi,hj,hh]
  obtain ⟨z,hz⟩ := hn
  obtain ⟨F,hm,rfl,hf⟩ := h
  have he : (∫ x, F (r.shift z x) ∂μ.map r.read) = ∫ x, F x ∂μ.map r.read := by
    rw [← integral_map (r.law z).measurable.aemeasurable hm.aestronglyMeasurable,(r.law z).map_eq]
  have hw : conj (charFn i z)*(∫ x, F x ∂μ.map r.read) =
      conj (charFn j z)*(∫ x, F x ∂μ.map r.read) := by
    conv_rhs => rhs;rw [← he]
    rw [← integral_const_mul,← integral_const_mul]
    exact integral_congr_ae (.of_forall (hf z))
  simp only [avg,Function.comp_apply]
  rw [← integral_map r.meas.aemeasurable hm.aestronglyMeasurable]
  exact (mul_eq_mul_right_iff.mp hw).resolve_left (fun h => hz
    (by simpa only [starRingEnd_self_apply] using congrArg conj h))

theorem Action.mode (F : D → UnitTorusOperator) (hm : ∀ u, Measurable (fun x => F x u))
    (h : ∀ z x u, F (r.shift z x) (torusTranslationIsometry z u) =
      torusTranslationIsometry z (F x u)) (i j : I) :
    r.Frequency i j (fun x => ⟪e i,F (r.read x) (e j)⟫_ℂ) := by
  refine ⟨fun x => ⟪e i,F x (e j)⟫_ℂ,(innerSL ℂ (e i)).measurable.comp (hm _),rfl,?_⟩
  intro z x
  have hh := congrArg (fun u => (torusOperatorFourierBasis 1).repr u i) (h z x (e j))
  have hs : torusTranslationIsometry z (e j) = conj (charFn j z) • e j := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext l
    rw [Stay.repr_shift,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    by_cases hl : l = j
    · rw [hl]
    · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
        (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]
  dsimp only at hh
  rw [hs,Stay.repr_shift,map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] at hh
  rw [mul_comm]
  exact hh.symm

end Critical.Tangent.Cubic
