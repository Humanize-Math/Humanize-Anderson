import Critical.AlarmTensor
import Critical.AlarmAnchor
import Critical.StayStationary
import FixedMass.PhysicalCumulantJumpPointwise

/-! The retained kernel inherits realness and translation invariance
from the actual pre-change perturbation. The coupling can be chosen
separately for each torus displacement. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}

theorem kernel_stationary (V : Z → UnitTorusOperator)
    (hm : ∀ f, Measurable (fun z => V z f)) {t : ℝ} (ht : 0 < t)
    (x : UnitTorus) (π : Measure (Z × Z)) (hl : π.map Prod.fst = μ) (hr : π.map Prod.snd = μ)
    (hp : ∀ᵐ z ∂π, ∀ u, V z.2 (torusTranslationIsometry x u) =
      torusTranslationIsometry x (V z.1 u)) (y : Fin 2 × Bool → UnitTorus) :
    physicalHeatCumulant μ ht (fun _ : Fin 2 => V) ((x + ·) ∘ y) =
      physicalHeatCumulant μ ht (fun _ : Fin 2 => V) y := by
  let Y (a : Fin 2 × Bool → UnitTorus) (j : Fin 2) (z : Z) :=
    physicalHeatSmoothedKernel ht (V z) (a (j,false),a (j,true))
  have hm' (a) (j : Fin 2) : Measurable (Y a j) :=
    (innerSL ℂ (physicalHeatVector ht (a (j,false)))).measurable.comp (hm _)
  have pl : MeasurePreserving Prod.fst π μ := ⟨measurable_fst,hl⟩
  have pr : MeasurePreserving Prod.snd π μ := ⟨measurable_snd,hr⟩
  change uvOrderedCumulant μ (Y ((x+·) ∘ y)) = uvOrderedCumulant μ (Y y)
  rw [← uvOrderedCumulant_comp_measurePreserving pr _ (hm' _),
      ← uvOrderedCumulant_comp_measurePreserving pl (Y y) (hm' _)]
  apply uvOrderedCumulant_congr_ae
  intro j
  filter_upwards [hp] with z hz
  change ⟪physicalHeatVector ht (x+y (j,false)),V z.2 (physicalHeatVector ht (x+y (j,true)))⟫_ℂ =
    ⟪physicalHeatVector ht (y (j,false)),V z.1 (physicalHeatVector ht (y (j,true)))⟫_ℂ
  rw [← physicalHeatVector_translate,← physicalHeatVector_translate,hz,
    LinearIsometryEquiv.inner_map_map]

namespace Visit.Retained
variable {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained)
    {G : KineticMatrix} (hG : matrixCube G (1/8))

private theorem transfer (hd : (v.p.pre r.k).ref.D = (matrixKinetic G hG).D)
    (T : UnitTorusL2 →L[ℝ] UnitTorusL2) {y z : Z}
    (hu : ∀ u, (v.p.pre r.k).V z (T u) = T ((v.p.pre r.k).V y u))
    (hk : ∀ u, T ((matrixKinetic G hG).G u) = (matrixKinetic G hG).G (T u))
    (hc : ∀ u, Screen.corr v.p.a v.cut (T u) = T (Screen.corr v.p.a v.cut u))
    (f : UnitTorusL2) : r.effective z (T f) = T (r.effective y f) := by
  let K := matrixKinetic G hG
  let D := v.p.pre r.k
  let u (g : UnitTorusL2) : UnitTorusDomain := ⟨K.G (T g), K.inv.inDomain _⟩
  have he (f : UnitTorusDomain) : (u (K.D f) : UnitTorusL2) = T f := by
    change K.G (T (K.D f)) = _
    rw [← hk,K.inv.inverse_apply]
  have hop (f : UnitTorusDomain) :
      Local.op v.p.a (D.A z) v.cut (u (K.D f)) = T (Local.op v.p.a (D.A y) v.cut f) := by
    change D.A z (u (K.D f)) + Screen.corr v.p.a v.cut (u (K.D f)) =
      T (D.A y f + Screen.corr v.p.a v.cut f)
    rw [Sample.apply,Sample.apply,he,hu,hc,map_add,map_add]
    rw [show D.ref.D = K.D from hd]
    exact congrArg (fun x => x + T (D.V y f) + T (Screen.corr v.p.a v.cut f))
      (K.inv.apply_inverse _)
  have hi (g : UnitTorusL2) : r.inverse z (T g) = T (r.inverse y g) := by
    let l : UnitTorusDomain := ⟨r.inverse y g,(r.stage y).eqn.inDomain g⟩
    have hl : Local.op v.p.a (D.A y) v.cut l = g := (r.stage y).eqn.apply_inverse _
    have hj := (r.stage z).eqn.inverse_apply (u (K.D l))
    rw [hop,hl,he] at hj
    exact hj
  simp only [effective,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,hu,hi,map_add,map_neg]

private theorem conjugate (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

private theorem even_symbol (G : KineticMatrix) (k : Grid 4) :
    matrixSymbol G (-k) = matrixSymbol G k := by
  simp only [matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]

theorem real (hd : (v.p.pre r.k).ref.D = (matrixKinetic G hG).D)
    (ha : v.p.a = matrixHeat G hG) {z : Z}
    (hu : ∀ f, unitTorusL2Conjugation ((v.p.pre r.k).V z f) =
      (v.p.pre r.k).V z (unitTorusL2Conjugation f))
    (f : UnitTorusL2) : unitTorusL2Conjugation (r.effective z f) =
      r.effective z (unitTorusL2Conjugation f) := by
  symm
  apply r.transfer hG hd unitTorusL2Conjugation (fun u => (hu u).symm)
  · intro u
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold matrixKinetic
    rw [conjugate,symbolGreen_repr,symbolGreen_repr,conjugate,even_symbol,map_mul,
      map_inv₀,Complex.conj_ofReal]
  · intro u
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ha,Screen.corr_repr _ v.positive,conjugate,conjugate,
      Screen.corr_repr _ v.positive,map_mul,Complex.conj_ofReal]
    simp only [matrixHeat,even_symbol]

theorem translate (hd : (v.p.pre r.k).ref.D = (matrixKinetic G hG).D)
    (x : UnitTorus) {y z : Z}
    (hu : ∀ f, (v.p.pre r.k).V z (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((v.p.pre r.k).V y f)) (f : UnitTorusL2) :
    r.effective z (torusTranslationIsometry x f) =
      torusTranslationIsometry x (r.effective y f) := by
  let T := (torusTranslationIsometry x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  apply r.transfer hG hd T hu
  · intro u
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    change (torusOperatorFourierBasis 1).repr (torusTranslationIsometry x ((matrixKinetic G hG).G u)) k =
      (torusOperatorFourierBasis 1).repr ((matrixKinetic G hG).G (torusTranslationIsometry x u)) k
    unfold matrixKinetic
    rw [Stay.repr_shift,symbolGreen_repr,symbolGreen_repr,Stay.repr_shift,mul_assoc]
  · intro u
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    change (torusOperatorFourierBasis 1).repr (Screen.corr v.p.a v.cut (torusTranslationIsometry x u)) k =
      (torusOperatorFourierBasis 1).repr (torusTranslationIsometry x (Screen.corr v.p.a v.cut u)) k
    rw [Screen.corr_repr _ v.positive,Stay.repr_shift,Stay.repr_shift,
      Screen.corr_repr _ v.positive,mul_assoc]

end Visit.Retained

variable {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {Q : ProbabilityMeasure Z} {v : Visit (Q : Measure Z) valid}

theorem Visit.Retained.kernel (r : v.Retained) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hd : (v.p.pre r.k).ref.D = (matrixKinetic G hG).D)
    (ha : v.p.a = matrixHeat G hG)
    (hu : ∀ᵐ z ∂(Q : Measure Z), ∀ f, unitTorusL2Conjugation ((v.p.pre r.k).V z f) =
      (v.p.pre r.k).V z (unitTorusL2Conjugation f))
    (hc : Stay.Covariant Q (v.p.pre r.k))
    {B : ℝ} (hb : 0 ≤ B) (hV : ∀ᵐ z ∂(Q : Measure Z), ‖(v.p.pre r.k).V z‖ ≤ B)
    {t : ℝ} (ht : 0 < t) :
    Nonempty (Kernel (Q : Measure Z) r.effective ht) := by
  obtain ⟨A,hA,hHeat⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hh : 0 < v.cut := v.positive
  have hs : 0 < s.δ := s.pos
  refine ⟨⟨r.measurable_effective,A*(B+B*(v.cut/(10*s.δ))*B),by positivity,?_,?_,?_⟩⟩
  · filter_upwards [hV] with z hz
    exact fun y => (hHeat _ _).trans (mul_le_mul_of_nonneg_left (r.effective_norm hb z hz) hA)
  · filter_upwards [hu] with z hz
    rintro ⟨x,y⟩
    exact physicalHeatSmoothedKernel_real_of_conjugation ht _ (r.real hG hd ha hz) x y
  · intro x y
    obtain ⟨π,hl,hr,h⟩ := hc x
    exact kernel_stationary _ r.measurable_effective ht x π hl hr
      (h.mono fun _ hz => r.translate hG hd x hz) y

end Critical.Shield.Alarm

