import Critical.RadialCompareCourse

/-! Replay and translation for a physical cutoff observed along
either nominal schedule, with the same law at the base. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N M K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup M (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open RealAxis.HeatSymbol

open Alarm

variable (ht : Fits q.setup M ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ) (hg : q.setup.Good M ⌊p.i.length⌋₊)


open Alarm.Mass Alarm.Mass.Force

theorem fixed_read_field (u : SectionAt r) (z : Space Ω) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B M p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.fixedTape W φ q p r h u ht hp hd hg u.k
    y.field (m.data W φ p.i r u.k z) = courseField a u.k (-u.s) z := by
  intro a y
  let d := p.kinetic
  let e := Readout.reference p
  let hn := h.good.2.1.1
  have he : y.b.V (m.data W φ p.i r u.k z) = (a.pre u.k).V z := by
    change (m.startAt p.i r B p.c d e hn u.k u.k).V (m.data W φ p.i r u.k z) =
      (m.live W φ p.i r B p.c d e hn u.k).start.V z
    cases u.k with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ p.i r B p.c d e hn (k+1) z k (Nat.le_succ k) (fun _ => true)
  rw [← y.arc_field,arcPotential,he]
  rfl

theorem fixed_field_ident (u : SectionAt r) (x : ℝ) {Y : Type} [MeasurableSpace Y]
    (F : UnitTorusOperator → Y)
    (hF : ∀ {I : Type} [MeasurableSpace I] (U : I → UnitTorusOperator),
      (∀ f, Measurable (fun i => U i f)) → Measurable (F ∘ U)) :
    let a := Alarm.physical W φ m (L+1) B M p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let b := m.fixedContact W φ q p r h u ht hp hd hg
    IdentDistrib (F ∘ b.field) (F ∘ courseField a u.k (-u.s))
      (Seed.product P : Measure (ℕ → Ω)) (supply P) := by
  intro a b
  let y := m.fixedTape W φ q p r h u ht hp hd hg u.k
  let T := m.data W φ p.i r u.k
  have hm := m.data_measurable W φ p.i r u.k
  have htape : IdentDistrib (T ∘ restore W) T (Seed.product P : Measure (ℕ → Ω)) (supply P) :=
    ⟨(hm.comp (restore_measurable W)).aemeasurable,hm.aemeasurable,m.restore_law W φ p.i r u.k⟩
  have hh : y.field ∘ T = courseField a u.k (-u.s) :=
    funext fun z => m.fixed_read_field W φ q p r h ht hp hd hg u z x
  have he : y.field ∘ (T ∘ restore W) = b.field := by
    rw [← Function.comp_assoc,hh]
    funext z
    rw [Function.comp_apply,← b.arc_field]
    rfl
  rw [← he,← hh,← Function.comp_assoc,← Function.comp_assoc]
  exact htape.comp (hF y.field y.field_meas)



theorem fixed_tensor {I : Type} [Fintype I] (u : SectionAt r) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B M p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.fixedContact W φ q p r h u ht hp hd hg
    tensor (I := I) (Seed.product P : Measure (ℕ → Ω)) y.field (-y.s) =
      tensor (supply P) (courseField a u.k (-u.s)) (-u.s) := by
  classical
  intro a y
  funext z
  unfold tensor physicalHeatCumulant uvOrderedCumulant
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro b _
  let F (A : UnitTorusOperator) :=
    ∏ i : UVDependentBlock d b,
      physicalHeatSmoothedKernel (peeling (-u.s)) A (z (i.1,false),z (i.1,true))
  refine (m.fixed_field_ident W φ q p r h ht hp hd hg u x F ?_).integral_eq
  intro E _ V hm
  exact Finset.measurable_prod _ fun i _ =>
    (innerSL ℂ (physicalHeatVector (peeling (-u.s)) (z (i.1,false)))).measurable.comp
      (hm (physicalHeatVector (peeling (-u.s)) (z (i.1,true))))



theorem fixed_scalar_ident (u : SectionAt r) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B M p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.fixedContact W φ q p r h u ht hp hd hg
    IdentDistrib (Alarm.Kernel.constant y.field)
      (Alarm.Kernel.constant (courseField a u.k (-u.s)))
      (Seed.product P : Measure (ℕ → Ω)) (supply P) := by
  let e := torusOperatorMode 1 (0:Grid 4)
  refine m.fixed_field_ident W φ q p r h ht hp hd hg u x (fun A => (⟪e,A e⟫_ℂ).re) ?_
  intro I _ U hU
  exact Complex.continuous_re.measurable.comp ((innerSL ℂ e).measurable.comp (hU e))

theorem fixed_scalar_cost (u : SectionAt r) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B M p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let y := m.fixedContact W φ q p r h u ht hp hd hg
    let X := Alarm.Kernel.constant (courseField a u.k (-u.s))
    variance (Alarm.Kernel.constant y.field) (Seed.product P : Measure (ℕ → Ω)) =
        variance X (supply P) ∧
      (y.mean (Seed.product P) 0 0).re = radiusTime (-u.s)*(∫ z, X z ∂supply P) := by
  intro a y X
  have he := m.fixed_scalar_ident W φ q p r h ht hp hd hg u x
  refine ⟨he.variance_eq,?_⟩
  unfold Contact.mean
  simp_rw [y.entry_re]
  rw [integral_const_mul,integral_complex_ofReal,he.integral_eq,← Complex.ofReal_mul,
    Complex.ofReal_re]
  rfl



variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem fixed_covariant (u : SectionAt r) (hm : MovingProbes m) :
    Stay.Covariant (Seed.product P) (m.fixedContact W φ q p r h u ht hp hd hg).unsmoothed := by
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
  have H (l : ℕ → Ω) : b.A (T (restore W l)) = (m.movingStage W φ q p r h u.k).start.A l :=
    m.same_start W φ p.i r B p.c d D hn u.k u.k le_rfl _
  change (m.movingStage W φ q p r h u.k).start.A w.2 _ =
    torusTranslationIsometry z ((m.movingStage W φ q p r h u.k).start.A w.1 v)
  rw [hv,← H,← H,← hw]
  exact (hm.replay r D hn u.k p.i B p.c d z (T (restore W w.1)) ht₁ u.k).2 v


end Critical.Shield.Method
