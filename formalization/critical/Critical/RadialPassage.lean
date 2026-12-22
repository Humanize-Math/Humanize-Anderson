import Critical.RadialRoute

/-! Inductive realization of the surviving paths. In particular,
a prospective first violation cannot be passed over by clipping. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialPassFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan


namespace Vary
open MeanPath Shooting
variable {b : MassBox φ} {i : Cutoff} {n k : ℕ} {A : ℝ}
  {t : Launch W i b}
  {c : ℕ → ℝ → Course (Space Ω) m}
  {D : Set ℝ}

variable {I : Interval}

def Control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J R A : ℝ) (k : ℕ) : Prop :=
  ∀ (a : Course (Space Ω) m), scale k ≤ a.i.length → AdmissibleRecord W φ q m L B J a →
    RadialBound a P R A

theorem Passage.radial (h : Passage t c L B J A n D)
    (hi : 1 ≤ i.length) (hk : k < i.last) (hn : n < i.last+1-k)
    (hr : Control W φ m L B J b.B A k) : ∀ z ∈ D, RadialBound (c n z) P b.B A := by
  intro z hz
  exact hr _ ((i.stop_lower hi hk hn).trans_eq (h.times z hz).symm) (h.valid z hz)

theorem Passages.arrived (h : Passages t c L B J A k)
    (hi : 1 ≤ i.length) (hk : k < i.last) (hA : 6*b.B ≤ A)
    (hr : Control W φ m L B J b.B A k)
    (ho : I.1 ≤ I.2) (hd : points I ⊆ points (b.ends i)) (hn : n ≤ i.last+1-k)
    (hg : ∀ l ≤ n, ∀ z ∈ points I, |(t.plan c A k).F l z| ≤ b.B) :
    Arrived t c A n (points I) := by
  induction n with
  | zero => exact arrived_zero hd (hg 0 le_rfl)
  | succ n ih =>
    have hp := ih (Nat.le_of_succ_le hn) (fun l hl => hg l (Nat.le_succ_of_le hl))
    have ht := h n hn I ho hp
    have hu := ht.radial hi hk hn hr
    refine ⟨hd,hp.first,hp.stop,hp.actual,hp.margin,fun l hl => hg (l+1) hl,?_⟩
    intro l hl z hz
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|hlt
    · subst l
      exact retained (ht.valid z hz) b.pos.1 (by linarith only [hA,b.pos.1]) (hu z hz)
        (hg (n+1) le_rfl z hz)
    exact hp.past l hlt z hz

theorem Passage.radii (h : Passage t c L B J A n D)
    (hi : 1 ≤ i.length) (hk : k < i.last) (hn : n < i.last+1-k)
    (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k) {p : Series m P D}
    (hp : ∀ z ∈ D, p.course z = c n z) (hd : D.Nonempty) :
    p.mesh.r 0 ≤ -β*i.stopLength n ∧ 10 ≤ p.mesh.r p.mesh.k - (-β*i.stopLength n) := by
  obtain ⟨z,hz⟩ := hd
  have ha := h.valid z hz
  rw [← hp z hz] at ha
  obtain ⟨hl,hu⟩ := ha.times hb
  have he := h.times z hz
  rw [← hp z hz] at he
  rw [p.size z hz,p.clocks z hz,he] at hu
  rw [p.clocks z hz,he] at hl
  refine ⟨hl.trans (mul_le_mul_of_nonpos_left
    (i.stop_separation hi (by omega : n ≤ i.last)).2 (neg_nonpos.mpr q.beta.le)),?_⟩
  rw [hu]
  exact i.stop_gap q.beta hi ht hk hn

end Vary
end Critical.Shield.Method
