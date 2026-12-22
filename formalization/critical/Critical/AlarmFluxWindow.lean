import Critical.AlarmFluxChain
import Critical.AlarmTestingClock
import FixedMass.RarePhysicalOuterPairing
import FixedMass.RarePhysicalLinearTensor
import FixedMass.RareCenteredTestedLaplacian

/-! Exact identification of the heat vectors in a tensor statistic.
The period may depend on the observation and the input density.
Only containment of the support is needed for this identity. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux


theorem chart_endpoint (z : UnitTorus) (L : ℝ) [Fact (0 < L)]
    (e : Endpoint) (hs : tsupport e.f ⊆ rareCenteredOpenCell L) :
    (chart z L).adjoint e.test = torusTranslationIsometry z ((L:ℂ) • unitCoarseTestL2
      (rarePhysicalOuterTest L e.regular.continuous e.compact hs)) := by
  let c := rarePhysicalOuterTest L e.regular.continuous e.compact hs
  let w := (L:ℂ) • unitCoarseTestL2 c
  have he : rareTorusRescaling L w = rareCenteredComplexRestriction L e.test :=
    (rareCenteredComplexRestriction_eq_rarePhysicalOuterTest L e.regular.continuous
      e.compact hs e.test e.lp.coeFn_toLp).symm
  have hw : rareCenteredUnitRealification L w = e.test := by
    apply rareCenteredUnitRealification_eq_of_rescaling_restriction L w _ he
    filter_upwards [e.lp.coeFn_toLp] with y hy hn
    change e.test y = e.f y at hy
    rw [hy]
    exact Classical.byContradiction fun hz => hn
      (rareCenteredOpenCell_subset L (hs (subset_tsupport _ hz)))
  have hr : unitTorusL2Conjugation w = w := by
    unfold w
    rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal]
    congr 1
    apply Lp.ext
    filter_upwards [unitTorusL2Conjugation_coe (unitCoarseTestL2 c),
      unitCoarseTestL2_ae_coe c] with y hy hc
    rw [hy,hc,Complex.conj_ofReal]
  have hi : chart z L (torusTranslationIsometry z w) = e.test := by
    rw [chart_apply,← torusTranslationIsometry_symm,LinearIsometryEquiv.symm_apply_apply,hw]
  rw [← hi]
  exact chart_exact z L (shift_real z hr)

theorem dilate (z : UnitTorus) {r : ℝ} (hr : 0 < r)
    (e : Endpoint) (hs : tsupport e.f ⊆ rareCenteredOpenCell (1/r)) (n : ℕ)
    {α t s : ℝ} (ha : 0 < α) (ht : 0 < t) (hn : 0 ≤ s)
    (h : α*t = s+r^2*e.t n) :
    letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
    terminalSmoothing α t ha.le ht ((chart z (1/r)).adjoint e.test) =
      torusTranslationIsometry z (((r⁻¹:ℝ):ℂ) •
        torusFourierHeat s hn (unitCoarseTestL2 (e.window hr n))) := by
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  have he : ∀ f : UnitTorusL2, terminalSmoothing α t ha.le ht (torusTranslationIsometry z f) =
      torusTranslationIsometry z (terminalSmoothing α t ha.le ht f) := by
    intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [terminalSmoothing_repr,Stay.repr_shift,Stay.repr_shift,terminalSmoothing_repr,← mul_assoc]
  have hc : torusFourierHeat (L := 1) (α*t) (mul_nonneg ha.le ht.le) =
      torusFourierHeat (L := 1) (s+r^2*e.t n)
        (add_nonneg hn (mul_nonneg (sq_nonneg r) (e.positive n).le)) := by
    congr 1
  rw [chart_endpoint z _ e hs,he,map_smul,terminalSmoothing_eq_torusFourierHeat,hc,
    ← torusFourierHeat_unit_add_apply hn (mul_nonneg (sq_nonneg r) (e.positive n).le),
    ← unitCoarseTestL2_residualHeatTest,
    unitCoarseResidualHeatTest_rarePhysicalOuterTest hr (e.positive n),
    show (1:ℝ)/r = r⁻¹ by rw [one_div]]
  rfl

theorem endpoint (b : Visit (law P : Measure (Space Ω)) scope) (d : ℕ)
    (ω : Space Ω) (e : Endpoint) (n : ℕ)
    (hs : tsupport e.f ⊆ rareCenteredOpenCell (1/b.radius))
    {α s : ℝ} (ha : 0 < α) (hn : 0 ≤ s)
    (h : α*b.stamp d = s+b.time*e.t n) :
    input b d ha ω e.test = torusTranslationIsometry b.site.z (((b.radius⁻¹:ℝ):ℂ) •
      torusFourierHeat s hn (unitCoarseTestL2 (e.window b.radius_pos n))) := by
  have ht : b.radius^2 = b.time := Real.sq_sqrt (b.p.r.pos _).le
  have he := dilate b.site.z b.radius_pos e hs n ha (b.stamp_pos d) hn (by rw [ht]; exact h)
  letI : Fact (0 < (1:ℝ)/b.radius) := ⟨one_div_pos.mpr b.radius_pos⟩
  have hv : (b.site.window ω).view = chart b.site.z (1/b.radius) := by
    unfold Window.view
    congr 1
    exact (one_div _).symm
  rw [input,hv]
  exact he

end Flux
end Critical.Shield.Alarm

