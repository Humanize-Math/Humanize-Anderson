import PaperAlignment.SingleRecord
import Critical.ContactRawShift
import Critical.ShortRunShift

/-! A complete prefix at an arbitrary recorded radius. The probability
law is the full physical source. The change of reference occurs after
the tape has been replayed and is equivariant for every translation. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} {q : Plan β} (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
  (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ) (u : SectionAt r)
local notation "Y₀" => recordContact W φ m p r h ht hp hd u
variable (v : Reference (recordContact W φ m p r h ht hp hd u))

private theorem correction_shift (a : HeatSymbol) (s : ℝ)
    (z : UnitTorus) (f : UnitTorusL2) :
    a.L s (torusTranslationIsometry z f) = torusTranslationIsometry z (a.L s f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Stay.repr_shift,HeatSymbol.L,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    Stay.repr_shift,mul_assoc]

private theorem changed_shift {y : Contact (Space Ω) β} (a : Reference y)
    (z : UnitTorus) {x w : Space Ω}
    (hb : ∀ f : UnitTorusDomain, y.b.A w (p.translateDomain z f) =
      torusTranslationIsometry z (y.b.A x f)) (f : UnitTorusDomain) :
    a.changed.b.A w (p.translateDomain z f) =
      torusTranslationIsometry z (a.changed.b.A x f) := by
  have he (ω : Space Ω) (g : UnitTorusDomain) :
      a.changed.b.A ω g = y.b.A ω g + (a.heat.L y.s - y.a.L y.s) g := by
    rw [Sample.apply,Sample.apply]
    change y.b.ref.D g + (y.b.V ω + (a.heat.L y.s - y.a.L y.s)) g = _
    rw [ContinuousLinearMap.add_apply,add_assoc]
  rw [he,he,hb,p.translateDomain_coe,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sub_apply,correction_shift,correction_shift,map_add,map_sub]

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem recorded_stationary (hm : MovingProbes m) :
    Stay.Covariant (Shield.law P) v.changed.unsmoothed := by
  intro z
  let T := m.data W φ p.i r u.k
  have hT : Measurable T := m.data_measurable W φ p.i r u.k
  obtain ⟨π,h₁,h₂,hπ⟩ := Sampling.couple (Shield.law P : Measure (Space Ω)) hT
    (Alarm.tape_preserving W φ p.i m r u.k z)
    (measurableSet_eq_fun measurable_fst (hT.comp measurable_snd))
  refine ⟨π,h₁,h₂,?_⟩
  let hn := h.good.2.1.1
  let d := p.kinetic
  let D := Readout.reference p
  have ht' : Transports z d.D d.D := transport_matrix (matrixCube_of_upper p.symm p.cube) z
  filter_upwards [hπ] with w hw
  change Alarm.move z (T w.1) = T w.2 at hw
  apply Contact.raw_shift (p:=p)
  apply changed_shift p v
  intro f
  have hv : p.translateDomain z f = relocate z f := by
    apply Subtype.ext
    rw [p.translateDomain_coe,relocate_coe]
  let b := m.startAt p.i r B p.c d D hn u.k u.k
  have H (l : Space Ω) : b.A (T l) = (m.live W φ p.i r B p.c d D hn u.k).start.A l :=
    m.same_start W φ p.i r B p.c d D hn u.k u.k le_rfl _
  change (m.live W φ p.i r B p.c d D hn u.k).start.A w.2 (p.translateDomain z f) =
    torusTranslationIsometry z ((m.live W φ p.i r B p.c d D hn u.k).start.A w.1 f)
  rw [hv,← H,← H,← hw]
  exact (hm.replay r D hn u.k p.i B p.c d z (T w.1) ht' u.k).2 f

end Critical.Shield.Reset.Comparison
end
