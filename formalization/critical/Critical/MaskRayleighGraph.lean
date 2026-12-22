import Critical.MaskPartitionGeometry
import FixedMass.ScreeningTranslate

/-!
# A centered graph-domain test space for moving torus balls

The coordinates of a domain vector are its free source in L². Restrict
the source space by the support of its Green image and an arbitrary
predicate on mass. The same countable dense tests then work at every
center by translation.
-/

noncomputable section
namespace Critical.Shield.Graph
open PAM4D FixedMass MeasureTheory Screen TopologicalSpace
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def ofSource : UnitTorusL2 →ₗ[ℂ] UnitTorusDomain :=
  (bareGreen 1 zero_lt_one).toLinearMap.codRestrict UnitTorusDomain
    (bareGreen_isDomainInverse 1 zero_lt_one).inDomain

theorem ofSource_coe (f : UnitTorusL2) :
    (ofSource f : UnitTorusL2) = bareGreen 1 zero_lt_one f := rfl

theorem ofSource_bare (u : UnitTorusDomain) : ofSource (bareDomainOperator 1 u) = u :=
  Subtype.ext ((bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply u)

theorem bare_ofSource (f : UnitTorusL2) : bareDomainOperator 1 (ofSource f) = f :=
  (bareGreen_isDomainInverse 1 zero_lt_one).apply_inverse f

private theorem translate_repr (y : UnitTorus) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (torusTranslationIsometry y f) k =
      conj (compactTorusCharacter 1 k (-y)) * (torusOperatorFourierBasis 1).repr f k := by
  let T := torusTranslationIsometry y
  have hh := T.inner_map_map (T.symm (torusOperatorMode 1 k)) f
  rw [T.apply_symm_apply] at hh
  simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  refine hh.trans ?_
  rw [show T.symm = torusTranslationIsometry (-y) from torusTranslationIsometry_symm y,
    torusTranslationIsometry_mode,inner_smul_left]

theorem source_shift (y : UnitTorus) (f : UnitTorusL2) :
    (ofSource (torusTranslationIsometry y f) : UnitTorusL2) =
      torusTranslationIsometry y (ofSource f : UnitTorusL2) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ofSource_coe,ofSource_coe,translate_repr]
  unfold bareGreen
  rw [torusFreeResolvent_repr,torusFreeResolvent_repr,translate_repr,mul_left_comm]

theorem mass_shift (y : UnitTorus) (f : UnitTorusL2) :
    mass (ofSource (torusTranslationIsometry y f)) = mass (ofSource f) := by
  rw [mass,source_shift,LinearIsometryEquiv.norm_map,mass]

theorem support_shift {x : UnitTorus} {w : ℝ} {f : UnitTorusL2}
    (h : Supported (ofSource f) (testing w x)) (y : UnitTorus) :
    Supported (ofSource (torusTranslationIsometry y f)) (testing w (x+y)) := by
  have hm : MeasurePreserving (fun z : UnitTorus => z-y) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-y))
  unfold Supported at h ⊢
  rw [source_shift]
  filter_upwards [torusTranslationIsometry_coe y (ofSource f : UnitTorusL2),
    hm.quasiMeasurePreserving.ae h] with z hz hs
  intro hi
  rw [hz]
  apply hs
  intro ho
  apply hi
  rw [testing,Metric.mem_closedBall,← dist_sub_right _ _ y,add_sub_cancel_right]
  exact ho

/-- Use P = (0 < ·) for Rayleigh quotients and P = (fun _ => True) for
unconstrained Dirichlet variational tests. -/
abbrev Test (w : ℝ) (P : ℝ → Prop) :=
  {f : UnitTorusL2 // Supported (ofSource f) (testing w 0) ∧ P (mass (ofSource f))}

theorem dense (w : ℝ) (P : ℝ → Prop) [Nonempty (Test w P)] :
    ∃ q : ℕ → Test w P, DenseRange q := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  letI : SecondCountableTopology UnitTorusL2 := inferInstance
  letI : SecondCountableTopology (Test w P) :=
    secondCountableTopology_induced (Test w P) UnitTorusL2 Subtype.val
  exact exists_dense_seq _

variable {w : ℝ} {P : ℝ → Prop}

def trial (y : UnitTorus) (f : Test w P) : UnitTorusDomain :=
  ofSource (torusTranslationIsometry y f.val)

theorem trial_coe (y : UnitTorus) (f : Test w P) :
    (trial y f : UnitTorusL2) = torusTranslationIsometry y (ofSource f.val : UnitTorusL2) :=
  source_shift y _

theorem supported (y : UnitTorus) (f : Test w P) :
    Supported (trial y f) (testing w y) := by
  simpa only [zero_add] using support_shift f.property.1 y

theorem mass_test (y : UnitTorus) (f : Test w P) : P (mass (trial y f)) := by
  rw [trial,mass_shift]
  exact f.property.2

theorem exists_trial {y : UnitTorus} {u : UnitTorusDomain} (hu : Supported u (testing w y))
    (hp : P (mass u)) : ∃ f : Test w P, trial y f = u := by
  let g := bareDomainOperator 1 u
  have he : ofSource g = u := ofSource_bare u
  have hs : Supported (ofSource g) (testing w y) := he.symm ▸ hu
  have h₀ : Supported (ofSource (torusTranslationIsometry (-y) g)) (testing w 0) := by
    simpa only [add_neg_cancel] using support_shift hs (-y)
  have h₁ : P (mass (ofSource (torusTranslationIsometry (-y) g))) := by
    rw [mass_shift,he]
    exact hp
  refine ⟨⟨_,h₀,h₁⟩,?_⟩
  change ofSource (torusTranslationIsometry y (torusTranslationIsometry (-y) g)) = u
  rw [← torusTranslationIsometry_symm,LinearIsometryEquiv.apply_symm_apply,he]

theorem continuous_trial (w : ℝ) (P : ℝ → Prop) (y : UnitTorus) :
    Continuous (fun f : Test w P => (trial y f : UnitTorusL2)) :=
  (bareGreen 1 zero_lt_one).continuous.comp
    ((torusTranslationIsometry y).continuous.comp continuous_subtype_val)

theorem continuous_center (f : Test w P) :
    Continuous (fun y : UnitTorus => (trial y f : UnitTorusL2)) := by
  simp_rw [trial_coe]
  exact continuous_unitTorusTranslation _

theorem measurable_trial (f : Test w P) :
    Measurable (fun y : UnitTorus => (trial y f : UnitTorusL2)) :=
  (continuous_center f).measurable

end Critical.Shield.Graph

