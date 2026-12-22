import Critical.ContactMeanFirst
import Critical.ContactSeedHeight
import Critical.JointScanRecord

/-! A logarithmic look-back always ends before the start of the interval
under examination.  This uses only the preceding complete intervals. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPrefixClockFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

def cutPoint (b : Visit (law P : Measure (Space Ω)) scope) : ℝ :=
  Real.log (Real.sqrt b.cut)

theorem cut_length (b : Visit (law P : Measure (Space Ω)) scope) :
    b.p.r.logPoint (b.j+1) - cutPoint b = 20 * Real.log b.p.i.length := by
  have ht : 0 < b.time := b.p.r.pos _
  have hn := b.p.i.length_pos
  rw [Mesh.logPoint,min_eq_left b.inside,cutPoint,Visit.cut,Real.sqrt_sq (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hn,Visit.time]
  ring

theorem cut_strict (hn : 2 ≤ b.p.i.length) : b.cut < b.p.r.t b.j := by
  have ht : 0 < b.time := b.p.r.pos _
  have hn' := b.p.i.length_pos
  have hp := b.p.r.pos b.j
  have hu : b.time ≤ 2*b.p.r.t b.j := (b.p.r.drift b.j b.inside).2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) hp.le)
  have he : b.p.i.length^(-20:ℝ) ≤ 1/2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ b.p.i.length by linarith only [hn])
      (show (-20:ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg hn'.le,Real.rpow_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn
  rw [Visit.cut,mul_pow,Real.sq_sqrt ht.le]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he 2) ht.le) (by linarith only [hu,hp])

theorem cut_before (hn : 2 ≤ b.p.i.length) : cutPoint b ≤ b.p.r.logPoint b.j := by
  rw [Mesh.logPoint,min_eq_left b.inside.le]
  exact Real.log_le_log (Real.sqrt_pos.mpr b.positive) (Real.sqrt_le_sqrt (cut_strict hn).le)

theorem cut_prior (hn : 2 ≤ b.p.i.length) (r : b.Retained) : r.k < b.j := by
  rcases r.prior.eq_or_lt with he|hl
  · have hh := r.start
    rw [he] at hh
    exact (not_le_of_gt (cut_strict hn) hh).elim
  · exact hl

theorem cut_dichotomy (ho : Regular b.p) :
    b.p.r.logPoint (b.j+1) - b.p.r.logPoint 0 ≤ 21 * Real.log b.p.i.length ∨
    ∃ r : b.Retained, Real.log b.p.i.length ≤ r.logRadius (r.k+1) - r.logRadius 0 := by
  by_cases h : b.p.r.logPoint (b.j+1) - b.p.r.logPoint 0 ≤ 21 * Real.log b.p.i.length
  · exact Or.inl h
  have hl : Real.log b.p.i.length ≤ cutPoint b - b.p.r.logPoint 0 := by
    linarith only [h,cut_length b]
  rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),b.p.r.start] at hl
  have hs : 0 < b.p.τ := b.p.r.start ▸ b.p.r.pos 0
  have ht : b.p.τ ≤ b.cut := by
    by_contra! h'
    have hh := Real.log_lt_log (Real.sqrt_pos.mpr b.positive) (Real.sqrt_lt_sqrt b.positive.le h')
    unfold cutPoint at hl
    linarith only [hl,hh,Real.log_pos ho.large]
  obtain ⟨r⟩ := b.retain ho ht
  exact Or.inr ⟨r,by rw [r.log_first,r.log_last]; exact hl⟩

end Critical.Shield.Method
