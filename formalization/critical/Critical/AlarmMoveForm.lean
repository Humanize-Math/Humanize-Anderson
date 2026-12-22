import Critical.AlarmInvariant
import Critical.MaskRayleighGraph

/-! Transport on the Fourier domain and the exact fixed-domain
variational tests. Both the probe reading and the Rayleigh infimum
commute with moving the observation ball and the full potential. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def relocate (z : UnitTorus) (u : UnitTorusDomain) :=
  Graph.ofSource (torusTranslationIsometry z (bareDomainOperator 1 u))

theorem relocate_coe (z : UnitTorus) (u : UnitTorusDomain) :
    (relocate z u : UnitTorusL2) = torusTranslationIsometry z u := by
  rw [relocate,Graph.source_shift,Graph.ofSource_bare]

theorem relocate_surjective (z : UnitTorus) : Function.Surjective (relocate z) := by
  intro u
  refine ⟨relocate (-z) u,Subtype.ext ?_⟩
  rw [relocate_coe,relocate_coe,← torusTranslationIsometry_symm,LinearIsometryEquiv.apply_symm_apply]

theorem relocate_supported (z y : UnitTorus) (R : ℝ) (u : UnitTorusDomain) :
    Screen.Supported (relocate z u) (testing R (y+z)) ↔ Screen.Supported u (testing R y) := by
  have he {v : UnitTorusDomain} {w x : UnitTorus}
      (hv : Screen.Supported v (testing R x)) :
      Screen.Supported (relocate w v) (testing R (x+w)) :=
    Graph.support_shift (by rwa [Graph.ofSource_bare]) w
  refine ⟨fun h => ?_,he⟩
  have h₀ : relocate (-z) (relocate z u) = u := by
    apply Subtype.ext
    rw [relocate_coe,relocate_coe,← torusTranslationIsometry_symm,
      LinearIsometryEquiv.symm_apply_apply]
  simpa only [h₀,add_neg_cancel_right] using he (w := -z) h

def Transports (z : UnitTorus) (A B : Hamiltonian) : Prop :=
  ∀ u, B (relocate z u) = torusTranslationIsometry z (A u)

theorem transport_matrix {G : KineticMatrix} (hG : matrixCube G (1/8)) (z : UnitTorus) :
    Transports z (matrixKinetic G hG).D (matrixKinetic G hG).D := by
  let d := matrixKinetic G hG
  have he (f : UnitTorusL2) :
      d.G (torusTranslationIsometry z f) = torusTranslationIsometry z (d.G f) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold d matrixKinetic
    rw [Stay.repr_shift,symbolGreen_repr,symbolGreen_repr,Stay.repr_shift,mul_assoc]
  intro u
  have hh : relocate z u =
      (⟨d.G (torusTranslationIsometry z (d.D u)),d.inv.inDomain _⟩ : UnitTorusDomain) := by
    apply Subtype.ext
    change (relocate z u : UnitTorusL2) = d.G _
    rw [relocate_coe,he,d.inv.inverse_apply]
  rw [hh]
  exact d.inv.apply_inverse _

theorem transport_corr (a : RealAxis.HeatSymbol) (z : UnitTorus) {t : ℝ} (ht : 0 < t)
    (u : UnitTorusL2) :
    Screen.corr a t (torusTranslationIsometry z u) =
      torusTranslationIsometry z (Screen.corr a t u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Screen.corr_repr a ht,Stay.repr_shift,Stay.repr_shift,Screen.corr_repr a ht,mul_assoc]

namespace Transports
variable {z : UnitTorus} {A B : Hamiltonian} (h : Transports z A B)
  (a : RealAxis.HeatSymbol) {t : ℝ} (ht : 0 < t)

include h ht

theorem level (u : UnitTorusDomain) :
    Screen.level a (Screen.form B) t (relocate z u) =
      Screen.level a (Screen.form A) t u := by
  rw [Screen.level,Screen.level,Screen.form,Screen.form,h u,relocate_coe,transport_corr a z ht,
    LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map]

theorem reading (R : ℝ) (y : UnitTorus) (f : UnitTorusL2) :
    Local.reading a B t (testing R (y+z)) (torusTranslationIsometry z f) =
      Local.reading a A t (testing R y) f := by
  have he : Local.values a B t (testing R (y+z)) (torusTranslationIsometry z f) =
      Local.values a A t (testing R y) f := by
    ext x
    simp only [Local.values,Set.mem_setOf_eq]
    rw [(relocate_surjective z).exists]
    simp only [Local.trial,relocate_supported,h.level a ht,relocate_coe,
      LinearIsometryEquiv.inner_map_map]
  rw [Local.reading,Local.reading,Local.value,Local.value,he]

theorem rayleigh (R : ℝ) (y : UnitTorus) :
    Screen.rayleigh a (Screen.form B) t (testing R (y+z)) =
      Screen.rayleigh a (Screen.form A) t (testing R y) := by
  unfold Screen.rayleigh
  apply congrArg sInf
  ext x
  simp only [Set.mem_setOf_eq]
  rw [(relocate_surjective z).exists]
  simp only [relocate_supported,h.level a ht,Screen.mass,relocate_coe,
    LinearIsometryEquiv.norm_map]

end Transports
end Critical.Shield.Alarm

