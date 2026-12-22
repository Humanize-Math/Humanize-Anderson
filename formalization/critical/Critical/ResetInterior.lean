import Critical.ResetIncoming
import Critical.ResetAvailable
import Critical.SpatialReset
import Critical.SpatialFixed

/-! On the open integer window, the actual estimates of both
responses can be applied without changing the observation face. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 80000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {A R t : ℝ} {b : Course (Space Ω) m}

def Estimates (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (M : ℝ)
    (j : ℕ) (t : ℝ) :=
  ∀ y, Solution a j t y →
    Shield.Spatial.Estimate (supply P) y.response a.τ β M ∧
    Shield.Spatial.Estimate (supply P) y.fixedResponse a.τ β M

structure Available (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A M : ℝ) : Prop where
  small : 1/Real.sqrt M ≤ β/256
  actual : Nonempty (Gauge W φ m B M)
  reliable : ∀ (s : Gauge W φ m B M) {x}, Trajectory.Body.Safe β J M x →
    Reliable (s.sample x) P A
  start : ∀ (s : Gauge W φ m B M) {x}, Trajectory.Body.Safe β J M x →
    |heightAt (s.sample x) P 0 ((s.sample x).r.logPoint 0)| < A*(s.sample x).i.variance
  localBounds : ∀ (s : Gauge W φ m B M) {x i t},
    Trajectory.Body.Safe β J M x → Face (s.sample x) t i →
    priorSafe (s.sample x) P i →
    nearCap (s.sample x) P (A*(s.sample x).i.variance)
      (coupling (s.sample x).i.strength (s.sample x).i.ε) i t →
    Estimates (s.sample x) P M i t

theorem Available.past (h : Available W φ m B J A M)
    (s : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hf : Face (s.sample x) t i)
    (hc : StrictPrefix (s.sample x) P i t A ∨
      (i = 0 ∧ t = (s.sample x).r.logPoint 0)) :
    priorSafe (s.sample x) P i ∧ Estimates (s.sample x) P M i t := by
  have he : StrictPrefix (s.sample x) P i t A := by
    rcases hc with h|⟨rfl,rfl⟩
    · exact h
    intro j hj u hu ht
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [le_antisymm ht hu.1]
    exact h.start s hx
  have hn := he.near hf
  have hs := (h.reliable s hx).2 i hf.bound hn.1
  exact ⟨hs,h.localBounds s hx hf hs hn⟩

private theorem point_eq (he : Sync a b) (hi : ∀ l ≤ i, a.r.t l = b.r.t l) :
    heightAt a P i t = heightAt b P i t := by
  unfold heightAt courseField
  rw [he.symbol,he.phase i hi]

theorem Available.interior (h : Available W φ m B J A M)
    (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J M x)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (ht : t < -β*M)
    (hf : Face (s.rolling M x) t i)
    (hc : StrictPrefix (s.rolling M x) P i t A ∨ (i = 0 ∧ t = s.grid.logPoint 0)) :
    Paid W (s.rolling M x) ⌊N⌋₊ i ∧ Estimates (s.rolling M x) P M i t := by
  obtain ⟨s'⟩ := h.actual
  obtain ⟨hf',hu⟩ := rolling_face s s' x hl he ht hf
  have hh := s.rolling_sync s' x hl he
  have hc' : StrictPrefix (s'.sample x) P i t A ∨
      (i = 0 ∧ t = (s'.sample x).r.logPoint 0) := by
    rcases hc with h|⟨rfl,h₀⟩
    · exact .inl (h.transfer hh hf hf' hu)
    refine .inr ⟨rfl,h₀.trans ?_⟩
    change (s.rolling M x).r.logPoint 0 = _
    rw [Mesh.logPoint,Mesh.logPoint,min_eq_left (Nat.zero_le _),min_eq_left (Nat.zero_le _),
      hu 0 le_rfl]
  obtain ⟨hp,hq⟩ := h.past s' hx hf' hc'
  have hn : (⌊N⌋₊:ℝ) = ⌊(s'.sample x).i.length⌋₊ := by rw [s'.at_length,he]
  refine ⟨transfer_paid hh hn hu (paid_record (s'.valid hx) hf'.bound hp),?_⟩
  intro y hy
  rw [hh.start]
  exact hq y (transfer_solution hh hu hy)

theorem adjacent_faces (h : Reliable a P A)
    (hc : StrictPrefix a P i t A) (hf : Face a t i) (hg : Face a t (i+1)) :
    |heightAt a P i t - heightAt a P (i+1) t| ≤ a.i.variance := by
  have ht : withinCap a P (A*a.i.variance) (i+1) := by
    intro l hl v hv
    exact hc l (Nat.le_of_lt_succ hl) v hv
      (hv.2.trans ((a.r.logPoint_mono hl).trans hg.inside.1))
  rw [abs_sub_comm]
  exact h.1 _ hg.bound (h.2 _ hg.bound ht) _ (Nat.le_succ i) _ hf.inside hg.inside

theorem Available.adjacent (h : Available W φ m B J A M)
    (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J M x)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (ht : t < -β*M)
    (hf : Face (s.rolling M x) t i) (hg : Face (s.rolling M x) t (i+1))
    (hc : StrictPrefix (s.rolling M x) P i t A) :
    |heightAt (s.rolling M x) P i t - heightAt (s.rolling M x) P (i+1) t| ≤
      (s.rolling M x).i.variance := by
  obtain ⟨s'⟩ := h.actual
  obtain ⟨hf',hu⟩ := rolling_face s s' x hl he ht hf
  obtain ⟨hg',hv⟩ := rolling_face s s' x hl he ht hg
  have hh := s.rolling_sync s' x hl he
  rw [point_eq hh hu,point_eq hh hv,hh.input]
  exact adjacent_faces (h.reliable s' hx) (hc.transfer hh hf hf' hu) hf' hg'

end Critical.Shield.Reset
