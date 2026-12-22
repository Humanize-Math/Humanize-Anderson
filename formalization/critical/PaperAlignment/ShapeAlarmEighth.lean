import Critical.ContactEighthSupply
import Critical.ContactQuarterForms

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmEighth : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
open Alarm Topology RealAxis.HeatSymbol

theorem common_physical_cutoff (n : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ N in atTop, ∀ φ : UnitTorusMollifier, ∀ (p : Record.Point N L)
      (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := m.physicalContact W φ q p r h u ht hp hd
      ∀ ω a, ‖y.rawKernel (by norm_num : (0:ℝ) ≤ 1/4) ω a‖ ≤
        U / (Real.sqrt y.S)^4 * ShortTest.ShortAt.decay (Real.sqrt y.S) 16 a.1 a.2 ^ n := by
  obtain ⟨U,hU,hc⟩ := Contact.raw_cutoff (Ω := ℕ → Ω) n q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨U,hU,?_⟩
  filter_upwards [small_sections q.setup.beta] with N hn
  intro φ p r h ht hp hd u y ω
  obtain ⟨hu,hπ⟩ := hn y.S u.short
  exact hc (Real.sqrt_pos.mpr y.positive) hu hπ (matrixCube_of_upper p.symm p.cube)
    y ω rfl (Real.sq_sqrt y.positive.le).symm (m.prepared_contact W φ q p r h ht hp hd u ω)

theorem common_physical_reduced {f z₁ a : ℝ} (hf : 0 < f) (hz : 0 < z₁) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ φ : UnitTorusMollifier,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := m.physicalContact W φ q p r h u ht hp hd
      OffBall.Source.SmallPoints (Seed.product P : Measure (ℕ → Ω)) y.field y.eighth
        (Real.sqrt y.S) N (roughThreshold f N 4) z₁ K a →
        y.ReducedPoint (Seed.product P) (le_refl (1/4:ℝ)) p.g := by
  obtain ⟨C,b,hC,hb,hk⟩ := Contact.eighth_range (Ω := ℕ → Ω) q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨1/b,by positivity,?_⟩
  filter_upwards [small_sections q.setup.beta,OffBall.Source.threshold_moment hf ha hC,
    (tendsto_roughThreshold_atTop_zero f 4).eventually (ge_mem_nhds hz),
    eventually_ge_atTop (1:ℝ)] with N hu hn hz' hN
  intro φ p r h ht hp hd u y hs
  have hG := matrixCube_of_upper p.symm p.cube
  have hh : 0 < micro (L+1) B p.i := (r.pos 0).trans_eq r.start
  have hw := Real.sqrt_pos.mpr y.positive
  obtain ⟨hu',hπ⟩ := hu y.S u.short
  refine y.eighth_payment hG rfl (Seed.product P) (div_nonneg q.setup.bound hh.le)
    (fun z => Alarm.physical_bound W φ m hG h.good.2.1.1 r ht h hp
      (point_mass p.size.length p.mass) 0 (restore W z) u.k u.stop) ?_
  intro x v
  exact (OffBall.Source.near_moment hw hC hb (OffBall.Source.threshold hf hN) hz'
    y.field_meas (fun z => hk hw hu' hπ hG y rfl (Real.sq_sqrt y.positive.le).symm z
      (m.prepared_contact W φ q p r h ht hp hd u z)) hs x v).trans
    (hn p.g_positive p.coupling_scale)

open Alarm.OffBall.Source Alarm.Mass
theorem common_supply_reduced {f z₁ c : ℝ} (hf : 0 < f) (hz : 0 < z₁) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ φ : UnitTorusMollifier,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) (x : ℝ),
      let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 r
      let y := m.physicalContact W φ q p r h u ht hp hd
      NearPoints a P u.k (-u.s) f z₁ K c →
        y.ReducedPoint (Seed.product P) (le_refl (1/4:ℝ)) p.g := by
  obtain ⟨K,hK,hh⟩ := m.common_physical_reduced W q (L := L) (B := B) hf hz hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with N hn
  intro φ p r h ht hp hd u x a y hs
  exact hn φ p r h ht hp hd u (m.restore_points W φ q p r h ht hp hd u x hs)

open Alarm.OffBall.Collar
theorem common_tape_forms (hprof : m.Profiles) :
    ∃ D C c : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ N in atTop, ∀ φ : UnitTorusMollifier,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let j := u.k-1
      let w := Real.sqrt (time u.s)
      let y := m.tapeContact W φ q p r h ht hp hd u j
      ∀ {R : ℝ}, D*w ≤ R → ∀ {v z : Tape j} {x : UnitTorus}, matchOn j v z x R →
      FormError (y.b.A v) (y.b.A z) (w^2) (C*Real.exp (-(c*(R/w)))) (testing (R/4) x) := by
  obtain ⟨D,C,c,hD,hC,hc,hf⟩ := post_forms hprof
  refine ⟨D,C,c,hD,hC,hc,?_⟩
  filter_upwards [hf] with N hN
  intro φ p r h ht hp hd u j w y R hr v z x hx
  let a := Readout.reference p
  let hn := h.good.2.1.1
  let Q := m.startAt p.i r B p.c p.kinetic a hn j
  have hw : 0 < w := Real.sqrt_pos.mpr (time_pos u.s)
  have he : w^2 = time u.s := Real.sq_sqrt (time_pos _).le
  change FormError ((Q u.k).A v) ((Q u.k).A z) _ _ _
  by_cases hk : u.k = 0
  · rw [congrArg Q hk]
    have hr' := (mul_pos (zero_lt_one.trans_le hD) hw).trans_le hr
    have hg := hx.shrink (y := x) (ρ := R/4) (by rw [dist_self]; linarith only [hr'])
    intro f hh
    change w^2*|Screen.form ((base p.i B p.c p.kinetic j).A v) f -
      Screen.form ((base p.i B p.c p.kinetic j).A z) f| ≤ _
    rw [hg.base p.i B p.c p.kinetic f hh,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (by positivity) (Screen.mass_nn _)
  · have hs : u.k = j+1 := by unfold j; omega
    have hl : r.t (j+1) ≤ w^2 := by rw [he,← hs]; exact u.before
    have hu : w^2 ≤ 2*r.t (j+1) := by
      rw [he,← hs]
      exact u.after.trans (mul_le_mul_of_nonneg_right
        (by linarith only [q.setup.small]) (r.pos _).le)
    rw [congrArg Q hs]
    exact hN p.i r p.kinetic (matrixCube_of_upper p.symm p.cube) hn h.low h.hl h.hb
      (point_mass p.size.length p.mass) rfl hp j (prior_index W φ q p r h u) hw hl hu hr hx

end Critical.Shield.Method
end
