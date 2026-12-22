import Critical.ScoreSwitch

/-! The two schedules agree on the interior of a cell. On its last
slice approximate from within the same cell, retaining the clock. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open Reset (IncomingFacts)

private theorem priced (c : Core W φ m B J (2*R) N) (hn : N ≤ A)
    (t : ℝ) (x z : State) (v : Gauge W φ m B t)
    (hl : A ≤ t) (he : ⌊t⌋₊ = ⌊A⌋₊) (hx : Trajectory.Body.Safe β J t x)
    (p : s.Shot y) (hy : y ≤ -β*t) (hv : Through (v.sample x) P y (2*R))
    (h : s.Room (-t,x,z)) :
    h.Exclusion (s.grid.firstFace y) (crudePrice m) := by
  have hh (t' : ℝ) (ht : t' = -(-t)) (u : Gauge W φ m B t')
      (ha : A ≤ t') (hf : ⌊t'⌋₊ = ⌊A⌋₊) (hs : Trajectory.Body.Safe β J t' x)
      (hu : y ≤ -β*t') (hc : Through (u.sample x) P y (2*R)) :
      h.Exclusion (s.grid.firstFace y) (crudePrice m) := by
    subst t'
    exact c s hn h u ha hf hs p hu hc
  exact hh t (neg_neg t).symm v hl he hx hy hv

structure Covered (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop where
  core : Core W φ m B J (2*R) N
  grids : ∀ M ≥ N, Nonempty (Gauge W φ m B M)
  incoming : IncomingFacts W φ m B J R N
  large : 40 ≤ R
  positive : 0 < J
  long : 64*J < N

namespace Covered
variable (c : Covered W φ m B J R N)
include c

theorem boundary (hn : N ≤ A) (he : -w.1 = (⌊A⌋₊:ℝ)+1)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (h : s.Room w)
    (v : Gauge W φ m B (-w.1)) (hx : Trajectory.Body.Safe β J (-w.1) w.2.1)
    (p : s.Shot y) (hy : y ≤ -β*(-w.1)) (hv : Through (v.sample w.2.1) P y R) :
    h.Exclusion (s.grid.firstFace y) (crudePrice m) := by
  let f (t : ℝ) : Input := (-t,ramp (-w.1) w.2.1 t,w.2.2)
  have hc : ContinuousAt f (-w.1) := continuousAt_id.neg.prodMk
    ((ramp_cont w.2.1 (-w.1) v.pos).prodMk continuousAt_const)
  have ht : Tendsto f (𝓝[<] (-w.1)) (𝓝 w) := by
    have heq : f (-w.1) = w := by simp [f,ramp_eq w.2.1 v.pos]
    have h' : Tendsto f (𝓝[<] (-w.1)) (𝓝 (f (-w.1))) := hc.continuousWithinAt
    rwa [heq] at h'
  refine h.exclusion_limit p.bound (ht.frequently ?_)
  apply Eventually.frequently
  filter_upwards [ht.eventually hw,self_mem_nhdsWithin,
    ramp_through (s := s) c.incoming hn c.positive c.long c.large he hx hy hv] with t h₁ h₂ h₃
  obtain ⟨hl,hf,hs,hq⟩ := h₃
  obtain ⟨g⟩ := c.grids t (hn.trans hl)
  have h₀ : y < -β*t := hy.trans_lt (mul_lt_mul_of_neg_left h₂ (neg_neg_of_pos q.beta))
  have hg := (s.through g _ hl hf h₀).mp hq
  exact ⟨h₁,priced c.core hn t _ w.2.2 g hl hf hs p h₀.le hg h₁⟩

theorem strict (hn : N ≤ A) {n : ℕ} (hf : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (h : s.Room w)
    (hs : Vary.Site W φ m B J R N L n w) (p : s.Shot (-β*L)) :
    h.Exclusion (s.grid.firstFace (-β*L)) (crudePrice m) := by
  have hl : A ≤ -w.1 := ha.trans_le (max_le hs.bottom (by linarith only [hs.range.1.2]))
  have hu : -w.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [hf]; linarith only [hs.range.1.1]
  obtain ⟨v,j,hv⟩ := hs.gauge
  have hy := mul_le_mul_of_nonpos_left hs.top (neg_nonpos.mpr q.beta.le)
  rcases hu.eq_or_lt with he|he
  · exact c.boundary hn he hw h v hv.valid p hy hv.cap
  have he' := (Nat.floor_eq_iff (s.pos.le.trans hl)).mpr ⟨(Nat.floor_le s.pos.le).trans hl,he⟩
  apply c.core s hn h v hl he' hv.valid p hy
  intro i hi t ht ht'
  exact (hv.cap i hi t ht ht').trans (mul_le_mul_of_nonneg_right
    (by linarith only [c.large]) (v.sample w.2.1).i.variance_pos.le)

end Covered
end Gauge
end Critical.Shield.Method.Vary
