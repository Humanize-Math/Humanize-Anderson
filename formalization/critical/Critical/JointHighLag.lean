import Critical.JointHighLong

/-! A common schedule of earlier physical times for every positive
height observation, allowing the last time interval to be truncated.
The delay starts two steps back to avoid using the last mesh ratio. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ} {h : EuclideanRealL2}

def prev (b : Look Ω m) (d : ℕ) := b.j-(d+2)
def pastTime (b : Look Ω m) (d : ℕ) := b.a.r.t (b.prev d + 1)
def phase (b : Look Ω m) := b.a.r.t (b.j-1)/radiusTime b.x

theorem Valid.times (h : b.Valid W φ L B J rates e K) :
    b.a.r.t b.j ≤ radiusTime b.x ∧ radiusTime b.x ≤ 2*b.a.r.t b.j := by
  let hh := b.a.r.onArc h.level h.arc
  have hs := hh.before
  have ht := hh.after
  change _ ≤ (Real.exp (- -b.x))^2 at hs
  change (Real.exp (- -b.x))^2 ≤ _ at ht
  rw [neg_neg] at hs ht
  refine ⟨hs,ht.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) (b.a.r.pos _).le

theorem Valid.phase_mem (h : b.Valid W φ L B J rates e K) (hj : 1 ≤ b.j) :
    b.phase ∈ Icc (1/4) 1 := by
  have hk : b.j-1 < b.a.r.k := lt_of_lt_of_le (by omega) h.level
  have hh := b.a.r.drift _ hk
  rw [Nat.sub_add_cancel hj] at hh
  have ht := Mass.pos b.x
  exact ⟨(div_le_div_iff₀ (by norm_num) ht).mpr (by
    linarith only [hh.2,h.times.2,
      mul_le_mul_of_nonneg_right q.setup.small (b.a.r.pos (b.j-1)).le,b.a.r.pos (b.j-1)]),
    (div_le_one ht).mpr (hh.1.trans h.times.1)⟩

private theorem past_times {S T : ℝ} (r : Mesh q.setup S T)
    (j d : ℕ) (hj : j+d < r.k) :
    r.t (j+d) = (1+q.setup.g)^d*r.t j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← r.full (j+d) hj,ih (by omega),pow_succ',mul_assoc]

theorem Valid.back (h : b.Valid W φ L B J rates e K) (hj : d+2 ≤ b.j) :
    b.pastTime d / radiusTime b.x = b.phase / (1+q.setup.g)^d := by
  have he : b.prev d + 1+d = b.j-1 := by unfold prev; omega
  have hs : b.j-1 < b.a.r.k := lt_of_lt_of_le (by omega) h.level
  have ht := past_times b.a.r (b.prev d + 1) d (by rwa [he])
  rw [he] at ht
  have hg := q.setup.ratio
  have hx := Mass.pos b.x
  rw [phase,ht,pastTime]
  field_simp
  ring

structure Journey (v : ℕ → Look Ω m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B J : ℝ) (rates : Contact.Rates)
    (e : TailRange) (K : ℝ) where
  valid : ∀ n, (v n).Valid W φ L B J rates e K
  large : Tendsto (fun n => (v n).N) atTop atTop
  positive : ∀ n, 2 ≤ (v n).j
  long : Tendsto (fun n => (v n).j) atTop atTop
  start : ℝ
  pos : start ∈ Icc (1/4) 1
  limit : Tendsto (fun n => (v n).phase) atTop (𝓝 start)

theorem journey (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Journey (v ∘ ρ) W φ L B J rates e K) := by
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (hj.eventually_ge_atTop 2).frequently
  obtain ⟨c,hc,τ,hτ,ht⟩ := isCompact_Icc.tendsto_subseq
    (fun n => (hv (σ n)).phase_mem (le_trans (by decide : 1 ≤ (2:ℕ)) (hs n)))
  have hh := (hσ.comp hτ).tendsto_atTop
  exact ⟨σ ∘ τ,hσ.comp hτ,⟨⟨fun n => hv _,hN.comp hh,fun n => hs _,hj.comp hh,c,hc,ht⟩⟩⟩

namespace Journey
variable (a : Journey v W φ L B J rates e K)

def sub {θ : ℕ → ℕ} (ht : StrictMono θ) : Journey (v ∘ θ) W φ L B J rates e K :=
  ⟨fun n => a.valid (θ n),a.large.comp ht.tendsto_atTop,fun n => a.positive (θ n),
    a.long.comp ht.tendsto_atTop,a.start,a.pos,a.limit.comp ht.tendsto_atTop⟩

def depth (d : ℕ) := a.start/(1+q.setup.g)^d

theorem depth_pos (d : ℕ) : 0 < a.depth d :=
  div_pos ((by norm_num : (0:ℝ) < 1/4).trans_le a.pos.1)
    (pow_pos (add_pos zero_lt_one q.setup.ratio) _)

theorem depth_zero : Tendsto a.depth atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < 1+q.setup.g by linarith only [q.setup.ratio]))

theorem ratio (d : ℕ) :
    Tendsto (fun n => (v n).pastTime d / radiusTime (v n).x) atTop (𝓝 (a.depth d)) :=
  (a.limit.div_const _).congr' ((a.long.eventually_ge_atTop (d+2)).mono
    fun n hn => ((a.valid n).back hn).symm)

def testing (ω : ℕ → Space Ω) : TestingScale (fun n => (v n).window (ω n)) where
  period := period a.valid a.large ω
  α := 1/8
  nonnegative := by norm_num
  τ p := (v p.2).pastTime p.1
  positive _ := Mesh.pos _ _
  small := tendsto_rareIteratedLimit_of_fixed_limits a.ratio a.depth_zero

end Journey
end PointCut.Look
end Critical.Shield.Method
