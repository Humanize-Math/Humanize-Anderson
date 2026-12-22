import PaperAlignment.StayContact
import PaperAlignment.StayRegion
import Critical.ContactVolumePrefix

/-! The two faces of every insertion are controlled by the same strict
bound. A crossing yields a stopped estimate on the actual physical operator,
whose entry has the same expectation after lifting the white-noise space. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L)
open Alarm

theorem entry_copy_three (f : UnitTorusL2) :
    M (Seed.product P) (realEntry (RecordContour.original p φ (Seed.copy W 0)) f) =
    M P (realEntry (RecordContour.original p φ W) f) := by
  let A := realEntry p.directInverse f
  have hm : Measurable A := (show Continuous (fun T : UnitTorusOperator =>
    ((⟪f,T f⟫_ℂ).re:ℂ)) by fun_prop).measurable.comp p.directInverse_measurable
  have hh : Measurable Trajectory.FirstContact.H := Complex.continuous_re.measurable.comp
    (show Continuous (fun z : ℂ => 1 - Complex.I*z) by fun_prop).measurable.inv
  have ha := hh.comp hm
  change (∫ x, (Trajectory.FirstContact.H ∘ A) (φ.sample (Seed.copy W 0) p.i.ε x) ∂(Seed.product P : Measure (ℕ → Ω))) =
    ∫ x, (Trajectory.FirstContact.H ∘ A) (φ.sample W p.i.ε x) ∂(P : Measure Ω)
  rw [← integral_map (φ.measurable_sample (Seed.copy W 0) p.i.ε).aemeasurable
      (ha.aestronglyMeasurable (μ := (Seed.product P : Measure (ℕ → Ω)).map
        (φ.sample (Seed.copy W 0) p.i.ε))), Seed.copy_law W φ 0 p.i.positive]
  exact integral_map (φ.measurable_sample W p.i.ε).aemeasurable ha.aestronglyMeasurable

def StrictCap (B A : ℝ) (p : Record.Point N L) : Prop :=
  ∀ r : Mesh q.setup N (micro (L+1) B p.i),
    ∃ h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i,
      let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
      let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 r
      withinCap a P (A*p.g^2) (r.k+1)

theorem StrictCap.faces {A : ℝ} (hc : m.StrictCap W φ q B A p)
    (r : Mesh q.setup N (micro (L+1) B p.i)) :
    ∃ h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i,
      let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
      let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 r
      (∀ j ≤ r.k, ∀ t ∈ r.arc j, |heightAt a P j t| < A*p.g^2) ∧
      (∀ j < r.k, |heightAt a P j (r.logPoint (j+1))| < A*p.g^2 ∧
                   |heightAt a P (j+1) (r.logPoint (j+1))| < A*p.g^2) := by
  obtain ⟨h,hh⟩ := hc r
  exact ⟨h,fun j hj => hh j (Nat.lt_succ_of_le hj),fun j hj =>
    ⟨hh j (Nat.lt_succ_of_lt hj) _ (r.arc_right j),hh _ (Nat.succ_lt_succ hj) _ (r.arc_left _)⟩⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem guard_three (β : ℝ) (hβ : 0 < β) (hT : TalentiSharpSobolev4) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} {m : Method q.setup} (t : Survey W φ q m 2 B)
      (rates : Contact.Rates) (e : TailRange),
      β ≤ 10*q.δ → m.ReadyBasis φ (2+1) B →
      t.PrefixEstimates rates e (Outer.threshold φ + 1) →
      ∀ {f : UnitTorusL2}, StayProbe f → ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ N in atTop, ∀ p : Record.Point N 2,
      |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 →
      matrixCube p.G (1/Real.sqrt p.i.length) →
      δ ≤ 1 - M P (realEntry (RecordContour.original p φ W) f) →
      |p.c-1| < (Outer.threshold φ+1)*p.g^2/p.i.ε^2 ∧
      m.StrictCap W φ q B (rates.height φ β (Outer.threshold φ+1)) p := by
  filter_upwards [at_large_lengths_three W φ β] with B he
  intro q m t rates e hd hb hp f hf δ hδ
  let J := Outer.threshold φ + 1
  let a := 2*Real.exp (1/2)+1+auxCost_three f (contactBound β)
  let K := max (max 88 q.setup.loss.K) (max rates.K a)
  have hk : 88 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hk' : q.setup.loss.K ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hr : rates.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have ha : a ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hk
  have ev := he (L:=2) q m f (by norm_num) hk hk' hd ha hf t.moving hb
  have hi := Trajectory.Chart.small_coupling
    (kernels_interior_three φ (Seed.copy W 0) f hf K β hK hβ)
  have ho := Trajectory.Chart.small_coupling
    (interior_small_three (Q := Seed.product P) hf hK.le hδ)
  filter_upwards [hp.scan,t.local_scan rates J,t.reaches hT,t.encounters hT,ev,hi,ho,
    Outer.recorded_localization_three φ W hf hδ,eventually_ge_atTop (256:ℝ)]
    with N hc hl ht hu hv hi' ho' hm hN
  intro p hx hG hD
  have hmass := hm p hD
  have hG' : matrixCube p.G (1/16) := by
    intro i j
    refine (hG i j).trans (one_div_le_one_div_of_le (by norm_num) ?_)
    rw [p.size.length]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  refine ⟨hmass,fun r => ?_⟩
  by_contra hn
  have hlocal := hc p hmass hx hG
    (X := ∃ h : Start φ (Seed.copy W 0) q.setup (2+1) B N p.i,
      let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
      let c := Alarm.physical W φ m (2+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 r
      withinCap c P (rates.height φ β J*p.g^2) (r.k+1))
    ⟨r,fun h _ _ _ hcap _ => ⟨h,hcap⟩⟩
  have hreach := ht p rates.K J hx hmass.le (hl p hlocal) hn
  have hhit := m.encounter_hit W φ q p (m.encounter_mono W φ q p (hu p rates.K hreach) hr)
  have evidence := hv p hG' hhit _ Filter.EventuallyEq.rfl
  obtain ⟨d,⟨interior⟩⟩ := hi' p.i p.size _ evidence
  have hsmall := (ho' p.i p.size interior).smallLift.small
  rw [entry_copy_three W φ p f] at hsmall
  exact not_le.mpr hsmall hD

end Critical.Shield.Method

