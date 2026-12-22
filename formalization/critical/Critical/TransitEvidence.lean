import Critical.TransitInterval
import Critical.TransitTrigger

noncomputable section
namespace Critical.Shield.Alarm.Course
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEvidenceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {s : Seed.Plan β} {m : Method s.setup}
  (b : Course (Space Ω) m) (P : ProbabilityMeasure Ω)

def LocalFourth (f : ℕ) : Prop :=
  ∀ j < b.r.k, ∃ E : Set (Space Ω),
    (supply P).real E ≤ Real.exp (-(|m.badRate|+13)*b.i.length) ∧
    ∀ z ∉ E, ∀ (y : UnitTorus) (l : Fin (m.probes (Real.sqrt (b.r.t (j+1)))).m),
      let t := b.r.t (j+1)
      fourth (resolved (Local.op (sensorRef s.setup b.a) ((b.pre j).A z) t)
        ((m.probes (Real.sqrt t)).p l y)) ≤ b.i.length^f*t^2

def PlainFourth (f : ℕ) : Prop :=
  ∃ E : Set (Space Ω), (supply P).real E ≤ Real.exp (-80*b.i.length) ∧
    ∀ z ∉ E, fourth (b.plainVector z) ≤ b.i.length^f*b.greenScale^4

variable {b P} {f : ℕ} {S : ℝ}

theorem LocalFourth.risk (h : b.LocalFourth P f) : b.LowRisk P f := by
  intro j hj i
  obtain ⟨E,he,hf⟩ := h j hj
  refine (measureReal_mono ?_).trans he
  rintro z ⟨y,_,l,hl⟩
  by_contra hn
  refine (not_le.mpr hl) ((hf z hn y l).trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b.r.pos _).le ?_ _) (pow_nonneg b.i.length_pos.le _)
  rw [le_div_iff₀ (mul_pos (by norm_num) s.setup.pos)]
  exact mul_le_of_le_one_right (b.r.pos _).le
    (by linarith only [s.setup.small])

theorem PlainFourth.tail (h : b.PlainFourth P f) (hS : 4 ≤ S)
    (h₁ : b.N ≤ 2*S) (h₂ : b.N ≤ b.i.length) (h₃ : b.i.length ≤ 2*b.N) :
    b.fourthTail P S (f+1) := by
  obtain ⟨E,he,hf⟩ := h
  have hs : 0 < S := by linarith only [hS]
  have hl : b.i.length ≤ S^2 := by
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hS hs.le]
  have hu : b.i.length^f ≤ (S^f)^2 :=
    (pow_le_pow_left₀ b.i.length_pos.le hl f).trans_eq (pow_right_comm S 2 f)
  refine (measureReal_mono ?_).trans (he.trans (Real.exp_le_exp.mpr (by linarith only [h₂])))
  intro z hz
  by_contra hn
  refine (not_le.mpr hz) ((hf z hn).trans ?_)
  rw [Real.rpow_add_one hs.ne',Real.rpow_natCast]
  calc
    _ ≤ ((S^f)^2*S^2/2)*b.greenScale^4 := by
      refine mul_le_mul_of_nonneg_right (hu.trans ?_) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left
        (show 2 ≤ S^2 by nlinarith only [hS]) (sq_nonneg (S^f))]
    _ = _ := by ring

end Critical.Shield.Alarm.Course
