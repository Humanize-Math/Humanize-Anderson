import Critical.AlarmHalfTransfer

/-! A single stopped reading excludes every earlier crossing. This
argument applies to the actual mesh even if its length differs from
the length of its initial cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmHalfReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ} {s : Mesh q.half.setup M τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)} {s₁ : Mesh q.half.setup M (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}


open MeanPath
variable {R : ℝ} {a : Course (Space Ω) m}

def Small (P : ProbabilityMeasure Ω) (R : ℝ) (a : Course (Space Ω) m) : Prop :=
  |reading a P R (4*R)| ≤ R

theorem Small.below (h : Small P R a) (hr : 0 < R)
    (hc : ∀ i ≤ a.r.k, ContinuousOn (heightAt a P i) (a.r.arc i)) :
    ∀ i ≤ a.r.k, ∀ t ∈ a.r.arc i, |heightAt a P i t| < 4*R*a.i.variance := by
  intro i hi t ht
  by_contra! hhit
  have he : a.r.Reaches (heightAt a P) (4*R*a.i.variance) := ⟨i,hi,t,ht,hhit⟩
  obtain ⟨l,y,hy⟩ := he.earliest hc
  have hs : Stop a P (4*R*a.i.variance) l y :=
    ⟨hy.stop,hy.inside,hy.earlier,hy.current,fun _ => hy.hit⟩
  have hv := a.i.variance_pos
  unfold Small at h
  rw [hs.reading_eq] at h
  rw [clip_small hr h,abs_div,abs_of_pos hv,div_le_iff₀ hv] at h
  exact not_lt_of_ge (hy.hit.trans h) (mul_lt_mul_of_pos_right (by linarith only [hr]) hv)

theorem Small.actual (h : Small P R a) (hr : 0 < R)
    (hc : ∀ i ≤ a.r.k, ContinuousOn (heightAt a P i) (a.r.arc i)) :
    reading a P R (4*R) = terminalValue a P := by
  have hb := h.below hr hc
  have hs : Stop a P (4*R*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => hb i hi.le,fun t ht _ => hb _ le_rfl _ ht,
      fun h => (lt_irrefl _ h).elim⟩
  unfold Small at h
  rw [hs.reading_eq] at h ⊢
  exact clip_small hr h

theorem continuous (hM : M ≤ 2*N)
    (hc : ∀ i ≤ s₁.k, ContinuousOn
      (heightAt (physical W φ m.half L B M ρ c x hG hn s₁) P i) (s₁.arc i)) :
    ∀ i ≤ r₁.k, ContinuousOn
      (heightAt (physical W φ m L B N ρ c x hG hn r₁) P i) (r₁.arc i) := by
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · rw [r₁.last_arc]
    exact continuousOn_singleton _ _
  apply ((hc i (common r₁ s₁ hM hi).1).mono (included r₁ s₁ hM hi)).congr
  intro t _
  exact height (m := m) (W := W) (φ := φ) (hG := hG) (hn := hn) (r₁ := r₁) (s₁ := s₁)
    (x := x) (c := c) hM hi t

end Critical.Shield.Method.Half

