import Critical.RadialCompareRead
import Critical.JointValue

/-! Equality of the physical zero-mode readouts under the tape law,
the restored initial noise and the independent constant-mode law. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 810000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)



variable {c : ℝ} (s : Readout.Schedule c) (j : ℕ)

theorem at_cap {Z : Type} [MeasurableSpace Z] (a : Contact Z β)
    (ht : a.S = (s.d j)^2) (z : Z) :
    a.fixedOp z = s.physicalOrigin j (a.b.A z) := by
  have he : Screen.iso.L a.s =
      freeCorrection 1 ((s.d j)^2) zero_lt_one (sq_pos_of_pos (s.hd j)) := by
    rw [← Screen.corr_iso (sq_pos_of_pos (s.hd j)),← ht,a.corr_eq]
  rw [Contact.fixedOp,RealAxis.HeatSymbol.screened,he,Schedule.physicalOrigin]

theorem rawMean_ident (u : SectionAt r) (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B)
    (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)
    (hG : matrixCube p.G (β/256)) (hk : u.k = r.k)
    (htime : RealAxis.HeatSymbol.time u.s = (s.d j)^2) :
    let a := m.physicalContact W φ q p r h u ht hp hd
    (∫ z, (⟪zeroMode,a.fixedG z zeroMode⟫_ℂ).re ∂(Seed.product P : Measure (ℕ → Ω))) =
      m.rawMean W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 s j := by
  intro a
  let y := m.fixedTape W φ q p r h u ht hp hd h.good u.k
  let T := m.data W φ p.i r u.k
  let b := (m.live W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 u.k).start
  have hn : Screen.Near (Readout.reference p) β :=
    matrixHeat_near (matrixCube_of_upper p.symm p.cube) q.setup.beta hG
  have he (z : Space Ω) : y.b.A (T z) = b.A z :=
    m.same_start W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 u.k u.k le_rfl z
  have hi (z : Space Ω) : IsDomainInverse (s.physicalOrigin j (b.A z)) (y.fixedG (T z)) := by
    rw [← he,← at_cap s j y htime]
    exact (y.fixed_spec hn q.setup.short _).1
  let F (z : Tape u.k) := (⟪zeroMode,y.fixedG z zeroMode⟫_ℂ).re
  have hF : Measurable F := Complex.continuous_re.measurable.comp
    ((innerSL ℂ zeroMode).measurable.comp
      ((y.fixed_measurable hn q.setup.short).apply_continuousLinearMap zeroMode))
  have hm := m.data_measurable W φ p.i r u.k
  have hlaw : IdentDistrib (T ∘ restore W) T
      (Seed.product P : Measure (ℕ → Ω)) (supply P) :=
    ⟨(hm.comp (restore_measurable W)).aemeasurable,hm.aemeasurable,m.restore_law W φ p.i r u.k⟩
  refine Eq.trans ?_ ((hlaw.comp hF).integral_eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    have hi' : IsDomainInverse (s.physicalOrigin j (b.A (restore W z))) (a.fixedG z) := by
      change IsDomainInverse (s.physicalOrigin j (a.b.A z)) (a.fixedG z)
      rw [← at_cap s j a htime]
      exact (a.fixed_spec hn q.setup.short z).1
    rw [hi'.unique (hi _)]
    rfl
  · rw [rawMean,← hk]
    apply integral_congr_ae
    filter_upwards with z
    exact (s.physical_observation j b.A z (hi z)).symm

end Critical.Shield.Method
