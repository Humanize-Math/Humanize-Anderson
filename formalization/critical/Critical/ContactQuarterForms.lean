import Critical.ContactQuarterTape
import Critical.ContactQuarterLink
import Critical.ContactCoupling

/-! Contact observations of a prefix with no unused future noise. -/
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
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol


open Alarm.OffBall.Collar

theorem tape_forms (hprof : m.Profiles) :
    ∃ D C c : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ N in atTop,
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
  intro p r h ht hp hd u j w y R hr v z x hx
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
