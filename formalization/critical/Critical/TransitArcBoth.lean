import Critical.TransitArcPart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcBothInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem arc_states (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hv : (p.installed f A z J).valid i x j) :
    let w := (p.installed f A z J).record i x
    state j (w j) = p.vertexState i x j ∧
    state (j+1) (w (j+1)) = p.vertexState i x (j+1) := by
  intro w
  have ha : p.Cleared z J i x j := hv j le_rfl hl
  have hw : Trajectory.Body.Safe d.s.β J (scale (j+1)) (p.vertexState i x (j+1)) ∧
      (j+1 = i.last → ‖kinetic (p.vertexState i x (j+1))‖ ≤ z.D/scale (j+1)) := by
    rcases Nat.eq_or_lt_of_le hl with he|he
    · rw [show j+1=i.last from he]
      exact ⟨(ha.2 he).1,fun _ => (ha.2 he).2⟩
    have hh : p.Cleared z J i x (j+1) := hv _ (Nat.le_succ j) he
    exact ⟨hh.1,fun he' => (he.ne he').elim⟩
  exact ⟨(p.installed_agree f A z (J:=J) hi hj hl.le (fun _ _ => ha.1.toInside)).trans
      (p.snapshot_eq ha.1 (fun h => (hl.ne h).elim)),
    (p.installed_agree f A z (J:=J) hi (Nat.le_succ_of_le hj) hl
      (fun _ _ => hw.1.toInside)).trans (p.snapshot_eq hw.1 hw.2)⟩

theorem arc_between (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hc : (p.run i hi (hj.trans_lt hl)).GateCourse t A J H r)
    (ha : Arrived t (p.run i hi (hj.trans_lt hl)).observations A (i.last-j) {x})
    (h : Span W φ m B J b.B r (scale j) F E) (he : 0 ≤ E) :
    Recorded W φ m B J b.B (scale j) (p.vertexState i x j) ∧
    Recorded W φ m B J b.B (scale (j+1)) (p.vertexState i x (j+1)) ∧
    dist (F (scale j) (p.vertexState i x j)) (F (scale (j+1)) (p.vertexState i x (j+1))) ≤ 3*E := by
  have hk := hj.trans_lt hl
  rw [p.vertex_interior hi hk x hl]
  rcases Nat.eq_or_lt_of_le hl with ht|ht
  · rw [show i.last+1-j=2 by omega,show j+1=i.last from ht,p.vertex_top hi hk]
    rw [show i.last-j=1 by omega] at ha
    have hb := h.second hc ha hj ht
    rw [show j+1=i.last from ht] at hb
    exact hb
  let n := i.last-j
  have hn : n < i.last+1-k := by unfold n;omega
  have h₀ : i.stopLength n = scale (j+1) := by
    rw [← dyadic_index ht,show i.last-(j+1)+1 = n by unfold n;omega]
  have h₁ : i.stopLength (n+1) = scale j := dyadic_index hl
  have h₂ : scale j/2 ≤ i.stopLength (n+1) := by rw [h₁]; linarith only [scale_pos j]
  have h₃ : i.stopLength n ≤ 4*scale j := by rw [h₀,scale_succ]; linarith only [scale_pos j]
  have hh := h.body_step hc hn ha h₂ h₃
  rw [h₀,h₁] at hh
  rw [p.vertex_interior hi hk x ht,show i.last+1-(j+1)=n by unfold n;omega,
    show i.last+1-j=n+1 by unfold n;omega]
  exact ⟨hh.2.1,hh.1,hh.2.2.trans (by linarith only [he])⟩

end Batch
end Critical.Shield.Method.Vary
