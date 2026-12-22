import Critical.ContactRawKernel
import Critical.ContactShift

/-! Translation of the raw resolvent at any point of an arc.
Replaying the tape through its entire past avoids requiring a future
activation estimate or any bound on the contour parameter. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Stay ShortTest RealAxis
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type*} [MeasurableSpace Ω] {N L δ : ℝ} {p : Record.Point N L} {y : Contact Ω δ}

theorem Contact.raw_shift (z : UnitTorus) {x w : Ω}
    (hb : ∀ u : UnitTorusDomain, y.b.A w (p.translateDomain z u) =
      torusTranslationIsometry z (y.b.A x u)) (f : UnitTorusL2) :
    y.unsmoothed.V w (torusTranslationIsometry z f) = torusTranslationIsometry z (y.unsmoothed.V x f) := by
  have hl (v : UnitTorusL2) :
      y.a.L y.s (torusTranslationIsometry z v) = torusTranslationIsometry z (y.a.L y.s v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [repr_shift,HeatSymbol.L,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      repr_shift,mul_assoc]
  have hg (v : UnitTorusL2) :
      y.G w (torusTranslationIsometry z v) = torusTranslationIsometry z (y.G x v) := by
    let u : UnitTorusDomain := ⟨y.G x v,(y.inverse x).inDomain v⟩
    have hu : y.T x u = v := (y.inverse x).apply_inverse v
    have he : y.T w (p.translateDomain z u) = torusTranslationIsometry z v := by
      conv_rhs => rw [← hu]
      rw [T,T,HeatSymbol.screened_apply,HeatSymbol.screened_apply,hb,p.translateDomain_coe,
        hl,map_add]
    rw [← he,(y.inverse w).inverse_apply,p.translateDomain_coe]
  have hk (v : UnitTorusL2) : y.a.shortGreen y.s (torusTranslationIsometry z v) =
      torusTranslationIsometry z (y.a.shortGreen y.s v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [repr_shift,HeatSymbol.shortGreen,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,repr_shift,mul_assoc]
  change -(y.G w - y.a.shortGreen y.s) (torusTranslationIsometry z f) =
    torusTranslationIsometry z (-(y.G x - y.a.shortGreen y.s) f)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,hg,hk,map_neg,map_sub]

end Critical.Trajectory.FirstContact

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (u : SectionAt r)
  (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)

theorem raw_covariant (hm : MovingProbes m) :
    Stay.Covariant (Seed.product P) (m.physicalContact W φ q p r h u ht hp hd).unsmoothed := by
  intro z
  obtain ⟨π,h₁,h₂,hπ⟩ := m.coupled_tape W φ p.i r u.k z
  refine ⟨π,h₁,h₂,?_⟩
  let T := m.data W φ p.i r u.k
  let hn := h.good.2.1.1
  let d := p.kinetic
  let D := Readout.reference p
  have ht₁ : Transports z d.D d.D := transport_matrix (matrixCube_of_upper p.symm p.cube) z
  filter_upwards [hπ] with w hw
  change move z (T (restore W w.1)) = T (restore W w.2) at hw
  apply Contact.raw_shift (p := p)
  intro v
  have hv : p.translateDomain z v = relocate z v := by
    apply Subtype.ext
    rw [p.translateDomain_coe,relocate_coe]
  let b := m.startAt p.i r B p.c d D hn u.k u.k
  have H (l : ℕ → Ω) : b.A (T (restore W l)) = (m.reached W φ q p r h u.k).start.A l :=
    m.same_start W φ p.i r B p.c d D hn u.k u.k le_rfl _
  change (m.reached W φ q p r h u.k).start.A w.2 _ =
    torusTranslationIsometry z ((m.reached W φ q p r h u.k).start.A w.1 v)
  rw [hv,← H,← H,← hw]
  exact (hm.replay r D hn u.k p.i B p.c d z (T (restore W w.1)) ht₁ u.k).2 v

end Critical.Shield.Method
