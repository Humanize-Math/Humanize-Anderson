import Critical.ResetNeighborhood
import Critical.ResetInterior

/-! Approximate an endpoint by a countable family of actual schedules.
The random estimates are imposed only on this countable family.
A possible jump is tested using only the preceding arc. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact Topology
variable {A R t : ℝ} {D : Set ℝ} {f : ℝ → Trajectory.Body}

structure SequenceAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A N M : ℝ)
    (s : Gauge W φ m B N) (x : Trajectory.Body) (i : ℕ) (t : ℝ) where
  D : Set ℝ
  f : ℝ → Trajectory.Body
  atEnd : f M = x
  countable : D.Countable
  last : M ∈ D
  cont : ContinuousOn f D
  lower : ∀ l ∈ D, N ≤ l
  upper : ∀ l ∈ D, l ≤ (⌊N⌋₊:ℝ)+1
  safe : ∀ l ∈ D, Trajectory.Body.Safe β J l (f l)
  small : ∀ l ∈ D, 1/Real.sqrt l ≤ β/256
  r : ℕ → ℝ
  tend : Tendsto r atTop (𝓝[D] M)
  inside : ∀ n, r n ∈ D
  paid : ∀ n, Paid W (s.rolling (r n) (f (r n))) ⌊N⌋₊ i
  estimates : ∀ n, Estimates (s.rolling (r n) (f (r n))) P (r n) i t
  jump : ∀ n, Face (s.rolling M x) t (i+1) →
    let a := s.rolling (r n) (f (r n))
    |heightAt a P i t - heightAt a P (i+1) t| ≤ a.i.variance

theorem select (s : Gauge W φ m B N) (hM : M = (⌊N⌋₊:ℝ)+1)
    (hb : ∀ l ≥ N, Available W φ m B J A l) (hx : Trajectory.Body.Safe β J M x)
    (ht : t ≤ -β*M) (hi : Face (s.rolling M x) t i)
    (hc : StrictPrefix (s.rolling M x) P i t A ∨ (i = 0 ∧ t = s.grid.logPoint 0)) :
    Nonempty (SequenceAt W φ m B J A N M s x i t) := by
  have hn : N < M := (Nat.lt_floor_add_one N).trans_eq hM.symm
  have hm := s.pos.trans hn
  let f := approach x M
  let T := Slice β J N M x
  have he : f M = x := arrive x hm
  obtain ⟨hl,hu⟩ := neighborhood hx s.pos hn
  have hf : ContinuousOn f T := (approach_cont x M s.pos).mono
    (fun _ hl => hl.1.1)
  have hlo (l) (h : l ∈ T) : N ≤ l := h.1.1
  have hhi (l) (h : l ∈ T) : l ≤ (⌊N⌋₊:ℝ)+1 := h.1.2.trans_eq hM
  have hs (l) (h : l ∈ T) : Trajectory.Body.Safe β J l (f l) := h.2
  have hv : ∀ᶠ l in 𝓝[<] M,
      (l ∈ T ∧ l < M) ∧ (StrictPrefix (s.rolling l (f l)) P i t A ∨
        (i = 0 ∧ t = s.grid.logPoint 0)) := by
    have hh : ∀ᶠ l in 𝓝[<] M, l ∈ T ∧ l < M :=
      (Eventually.filter_mono hu self_mem_nhdsWithin).and self_mem_nhdsWithin
    rcases hc with h|h
    · have h' : StrictPrefix (s.rolling M (f M)) P i t A := by rw [he]; exact h
      exact hh.and (((strict_neighborhood s hf hlo hhi hs hl hi.bound h').filter_mono hu).mono
        fun _ h => .inl h)
    exact hh.and (.of_forall fun _ => .inr h)
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently hv.frequently
  let D := Insert.insert M (Set.range r)
  have hd : D ⊆ T := by
    rintro l (h|⟨n,rfl⟩)
    · exact h.symm ▸ hl
    exact (hr' n).1.1
  have hr₀ n : r n ∈ D := mem_insert_of_mem _ (mem_range_self n)
  have h₁ n : ⌊r n⌋₊ = ⌊N⌋₊ := by
    apply le_antisymm _ (Nat.floor_mono (hlo _ (hr' n).1.1))
    have hh := (Nat.floor_le (s.pos.le.trans (hlo _ (hr' n).1.1))).trans_lt
      ((hr' n).1.2.trans_eq hM)
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have h₂ n : t < -β*r n := ht.trans_lt (mul_lt_mul_of_neg_left
    (hr' n).1.2 (neg_neg_of_pos q.beta))
  have h₃ n : Face (s.rolling (r n) (f (r n))) t i := ⟨hi.bound,hi.inside⟩
  have h₄ n := (hb _ (hlo _ (hr' n).1.1)).interior s (hs _ (hr' n).1.1)
    (hlo _ (hr' n).1.1) (h₁ n) (h₂ n) (h₃ n) (hr' n).2
  refine ⟨⟨D,f,he,(Set.countable_range r).insert M,mem_insert _ _,hf.mono hd,
    fun l h => hlo l (hd h),fun l h => hhi l (hd h),fun l h => hs l (hd h),
    fun l h => (hb l (hlo _ (hd h))).small,r,
    tendsto_nhdsWithin_iff.mpr ⟨hr.mono_right nhdsWithin_le_nhds,.of_forall hr₀⟩,hr₀,
    fun n => (h₄ n).1,fun n => (h₄ n).2,?_⟩⟩
  intro n hg
  have h₅ : StrictPrefix (s.rolling (r n) (f (r n))) P i t A := by
    rcases (hr' n).2 with h|⟨h0,h₀⟩
    · exact h
    obtain ⟨s'⟩ := (hb _ (hlo _ (hr' n).1.1)).actual
    have hm := s.rolling_sync s' (f (r n)) (hlo _ (hr' n).1.1) (h₁ n)
    have hs' := (hb _ (hlo _ (hr' n).1.1)).start s' (hs _ (hr' n).1.1)
    intro l hl u ha hu
    have hh : l = 0 := Nat.eq_zero_of_le_zero (hl.trans_eq h0)
    subst l
    have he : u = s.grid.logPoint 0 := le_antisymm (hu.trans_eq h₀) ha.1
    rw [he,hm.input]
    have hz : s.grid.logPoint 0 = (s'.sample (f (r n))).r.logPoint 0 := by
      change (s.rolling (r n) (f (r n))).r.logPoint 0 = _
      rw [Mesh.logPoint,Mesh.logPoint,min_eq_left (Nat.zero_le _),min_eq_left (Nat.zero_le _),
        Mesh.start,Mesh.start,hm.start]
    rw [hz,heightAt,courseField,hm.symbol,hm.phase 0 (fun k hk => by
      obtain rfl := Nat.eq_zero_of_le_zero hk
      rw [Mesh.start,Mesh.start,hm.start])]
    exact hs'
  exact (hb _ (hlo _ (hr' n).1.1)).adjacent s (hs _ (hr' n).1.1)
    (hlo _ (hr' n).1.1) (h₁ n) (h₂ n) (h₃ n) ⟨hg.bound,hg.inside⟩ h₅

end Critical.Shield.Reset
