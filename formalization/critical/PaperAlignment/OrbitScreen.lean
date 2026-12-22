import PaperAlignment.OrbitForm
import Critical.Effective
import Critical.MaskedDamping
import Critical.GapComparison

noncomputable section
namespace Critical.Amplitude
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open Shield Shield.Pulse
open scoped FixedMass InnerProductSpace Topology ContinuousMap
local instance orbitScreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000


theorem isotropic_axisHeat (r : Axes) : AxisHeat r Screen.iso := by
  intro k
  change 1 + frequency (r.act k) = 1 + frequency k
  rw [frequency_invariant]

theorem pull_torusHeat (r : Axes) {t : ℝ} (ht : 0 ≤ t) (f : UnitTorusL2) :
    torusFourierHeat t ht (r.pull f) = r.pull (torusFourierHeat t ht f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_pull,torusFourierHeat_repr,torusFourierHeat_repr,repr_pull]
  have he : torusHeatSymbol 1 t (r.act k) = torusHeatSymbol 1 t k := by
    unfold torusHeatSymbol
    rw [frequency_action,r.act_sq]
  rw [he]

namespace AxisHeat
variable {r : Axes} {a : RealAxis.HeatSymbol} (ha : AxisHeat r a)

include ha

theorem kinetic : Intertwines r a.D a.D := by
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_pull,a.D_repr,a.D_repr,pullDomain_coe,repr_pull,ha k]

theorem L (s : ℝ) (u : UnitTorusL2) :
    a.L s (r.pull u) = r.pull (a.L s u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_pull,RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,repr_pull,ha k]

theorem shortGreen (s : ℝ) (u : UnitTorusL2) :
    a.shortGreen s (r.pull u) = r.pull (a.shortGreen s u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_pull,RealAxis.HeatSymbol.shortGreen,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,repr_pull,ha k]

theorem halfHeat (s : ℝ) (u : UnitTorusL2) :
    a.halfHeat s (r.pull u) = r.pull (a.halfHeat s u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_pull,RealAxis.HeatSymbol.halfHeat,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,repr_pull,ha k]

theorem F (s : ℝ) (u : UnitTorusL2) :
    a.F s (r.pull u) = r.pull (a.F s u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_pull,RealAxis.HeatSymbol.F,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,repr_pull,RealAxis.HeatSymbol.bridge,RealAxis.HeatSymbol.bridge,ha k]

end AxisHeat

namespace Intertwines
variable {r : Axes} {A B : Hamiltonian} (h : Intertwines r A B)
  {a : RealAxis.HeatSymbol} (ha : AxisHeat r a)

include h

theorem add_potential {U V : UnitTorusOperator} (he : ∀ f, V (r.pull f) = r.pull (U f)) :
    Intertwines r (A + U.toLinearMap.comp UnitTorusDomain.subtype)
      (B + V.toLinearMap.comp UnitTorusDomain.subtype) := by
  intro u
  change B (pullDomain r u) + V (pullDomain r u) = r.pull (A u + U u)
  rw [h,pullDomain_coe,he,map_add]

theorem damp (c : ℂ) : Intertwines r (RealAxis.damp A c) (RealAxis.damp B c) := by
  intro u
  change B (pullDomain r u) - c • (pullDomain r u:UnitTorusL2) =
    r.pull (A u - c • (u:UnitTorusL2))
  rw [h,pullDomain_coe,map_sub,map_smul]

include ha

theorem screened (s : ℝ) : Intertwines r (a.screened s A) (a.screened s B) :=
  h.add_potential (ha.L s)

theorem resolved {s : ℝ} {R S : UnitTorusOperator} (hR : IsDomainInverse (a.screened s A) R)
    (hS : IsDomainInverse (a.screened s B) S) (f : UnitTorusL2) :
    S (r.pull f) = r.pull (R f) := (h.screened ha s).inverse hR hS f

theorem effective {s : ℝ} {R S : UnitTorusOperator} (hR : IsDomainInverse (a.screened s A) R)
    (hS : IsDomainInverse (a.screened s B) S) (f : UnitTorusL2) :
    (-(a.F s * (S - a.shortGreen s) * a.F s)) (r.pull f) =
      r.pull ((-(a.F s * (R - a.shortGreen s) * a.F s)) f) := by
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ha.F,h.resolved ha hR hS,ha.shortGreen,map_neg,map_sub]

omit h ha in
theorem atDamping {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {b : Sample Ω} {c : Sample Ξ} {u : Ω} {v : Ξ}
    (ht : Intertwines r (b.A u) (c.A v)) {σ : ℝ} (hσ : 0 < σ) (f : UnitTorusL2) :
    c.atDamping σ v (r.pull f) = r.pull (b.atDamping σ u f) :=
  (ht.damp _).inverse (b.atDamping_spec _ hσ u) (c.atDamping_spec _ hσ v) f

end Intertwines
end Critical.Amplitude
