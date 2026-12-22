import Critical.AlarmLoose
import Critical.ContactArcJump
import Critical.ShortRate
import Critical.JointRates

/-! No additional jump bound is needed. A trusted site estimate on
the layer just inserted suffices even at the last node. -/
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


open Alarm.Mass

theorem step_small :
    ∀ᶠ N in atTop, ∀ {L B : ℝ} (p : Record.Point N L)
      (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (_ : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (_ : Principal p.kinetic)
      (_ : β ≤ 10*q.δ) {x : ℝ}, |x| ≤ 2*β/1000 →
      ∀ j < r.k, (Alarm.physical W φ m (L+1) B N p.i p.c x
        (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 r).trusted (supply P) j →
        r.StepBound (m.track W φ q p r h) j (p.g^2) := by
  obtain ⟨κ,hs⟩ := Mass.slope (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
  let C := jumpSize q.setup κ*(2*4+1)^4
  filter_upwards [ShortTest.exp_payment (2*Real.pi) β q.setup.beta 0 zero_lt_one,
    ShortTest.exp_payment C β q.setup.beta 1 zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with N h₁ h₂ hN
  simp only [pow_zero,pow_one,one_mul] at h₁ h₂
  intro L B p r h ht hp hd x hx j hj ha
  have hw : crossRadius r j ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  have hπ := (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*Real.pi)).trans h₁
  have he := deviation_small r j hj h.hl h.hb h.high h.offset hx
  have hi : N⁻¹ ≤ p.g^2 := by
    rw [inv_le_iff_one_le_mul₀ hN,mul_comm]
    have hb := one_le_pow₀ (n := 2) p.coupling_scale
    rwa [mul_pow,Real.sq_sqrt hN.le] at hb
  apply le_trans (m.step_bound W φ q p r h ht hp hd hj hs hπ (Real.exp_pos (-β*N)).le ?_)
    (h₂.trans hi)
  intro k
  let d := original W φ p.i B p.c p.kinetic
  have hr := m.alarms W r (Readout.reference p) h.good.2.1.1 d j k
  exact (measureReal_mono hr).trans ((ha.safe k).trans he)

end Critical.Shield.Method
