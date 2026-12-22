import Critical.TransitArcTrace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcPartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

variable {E : ℝ} {a : Descent W φ m B i k} {t : Launch W i b} {n : ℕ}
variable {A}

theorem Span.body_step (h : Span W φ m B J b.B r N F E)
    (hc : a.GateCourse t A J H r) (hn : n < i.last+1-k)
    (ha : Arrived t a.observations A n {x})
    (hm : N/2 ≤ i.stopLength (n+1)) (hN : i.stopLength n ≤ 4*N) :
    Recorded W φ m B J b.B (i.stopLength n) (a.body n x) ∧
    Recorded W φ m B J b.B (i.stopLength (n+1)) (a.body (n+1) x) ∧
    dist (F (i.stopLength (n+1)) (a.body (n+1) x))
      (F (i.stopLength n) (a.body n x)) ≤ E := by
  obtain ⟨hl,hu⟩ := i.stop_separation hc.size (show n ≤ i.last by omega)
  rw [a.next hn]
  exact h.ends hm (by linarith only [hl,hu]) hu hN (hc.follows n hn) (hc.state hn ha).2

theorem Span.cut (h : Span W φ m B J b.B r N F E)
    (hc : a.GateCourse t A J H r) (ha : Arrived t a.observations A 0 {x})
    (hN : N ≤ scale i.last) (hL : scale i.last ≤ 2*N) :
    Recorded W φ m B J b.B i.length (Trajectory.Body.entry i x) ∧
    Recorded W φ m B J b.B (scale i.last) (a.upperState hc.size hc.start x) ∧
    dist (F (scale i.last) (a.upperState hc.size hc.start x)) (F i.length (Trajectory.Body.entry i x)) ≤ E := by
  obtain ⟨hl,hu⟩ := i.dyadic hc.size
  obtain ⟨hj,hj'⟩ := a.cut_valid hc.size hc.start
  have hn : 0 < i.last+1-k := by have := hc.start; omega
  have hs := (hc.state hn ha).2
  have h₀ := hs _ hj _ hj'
  rw [neg_neg] at h₀
  have hb : N/2 ≤ i.stopLength (0+1) := by
    rw [Nat.zero_add,Cutoff.stopLength]
    linarith only [hl,hN,scale_pos i.last]
  have h₁ : i.stopLength 0 ≤ 4*N := by
    rw [Cutoff.stopLength]
    linarith only [hu,hL]
  have hw := (h.body_step hc hn ha hb h₁).1
  obtain ⟨hm,hM⟩ := i.stop_separation hc.size (Nat.zero_le i.last)
  have he := h hb (by linarith only [hm,hM]) hM h₁ _ _ (hc.follows 0 hn) hs _ hj _ hj'
  rw [neg_neg] at he
  exact ⟨hw,⟨i.length,⟨hl,hu.le⟩,h₀⟩,he⟩

theorem Span.second (h : Span W φ m B J b.B r (scale j) F E)
    (hc : a.GateCourse t A J H r) (ha : Arrived t a.observations A 1 {x})
    (hk : k ≤ j) (hl : j+1 = i.last) :
    Recorded W φ m B J b.B (scale j) (a.body 2 x) ∧
    Recorded W φ m B J b.B (scale (j+1)) (a.upperState hc.size hc.start x) ∧
    dist (F (scale j) (a.body 2 x)) (F (scale (j+1)) (a.upperState hc.size hc.start x)) ≤ 3*E := by
  have hh : scale i.last = 2*scale j := by rw [← hl,scale_succ,mul_comm]
  have h₀ : i.stopLength 0 ≤ 4*scale j := by
    rw [Cutoff.stopLength]
    linarith only [(i.dyadic hc.size).2,hh]
  have h₁ : scale j/2 ≤ i.stopLength 1 ∧ i.stopLength 1 ≤ 4*scale j := by
    rw [Cutoff.stopLength]
    constructor <;> linarith only [hh,(i.dyadic hc.size).1,(i.dyadic hc.size).2,scale_pos j]
  have h₂ : i.stopLength 2 = scale j := by
    rw [Cutoff.stopLength,show i.last-(0+1)=j by omega]
  have ha₀ := ha.earlier (Nat.zero_le 1)
  have hpre := (h.body_step hc (by omega) ha₀ h₁.1 h₀).2.2
  have ht := h.body_step hc (by omega) ha
    (by change scale j/2 ≤ i.stopLength 2; rw [h₂];linarith only [scale_pos j]) h₁.2
  obtain ⟨_,hc',he⟩ := h.cut hc ha₀ (by linarith only [hh,scale_pos j]) hh.le
  change Recorded _ _ _ _ _ _ _ _ ∧ Recorded _ _ _ _ _ _ (i.stopLength 2) (a.body 2 x) ∧
    dist (F (i.stopLength 2) (a.body 2 x)) (F (i.stopLength 1) (a.body 1 x)) ≤ E at ht
  rw [h₂] at ht
  change dist (F (i.stopLength 1) (a.body 1 x)) (F i.length (Trajectory.Body.entry i x)) ≤ E at hpre
  rw [hl]
  refine ⟨ht.2.1,hc',?_⟩
  have hleft := (dist_triangle _ _ _).trans (add_le_add ht.2.2 hpre)
  exact (dist_triangle_right _ _ _).trans ((add_le_add hleft he).trans (by linarith))

end Batch
end Critical.Shield.Method.Vary
