import Critical.JointScanPrices

/-! Any segment in the pre-decision scan, including segments which
begin at the retained cut and end strictly above it. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


section
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {R T H J C f z₁ c K a b η : ℝ} (d : Probe R T)

structure Segment (p l : ℕ) (a b R H : ℝ) : Prop where
  indices : p ≤ l
  last : l ≤ r.k
  start : a ∈ Icc (r.logRadius p) (r.logRadius (p+1))
  stop : b ∈ Icc (r.logRadius l) (r.logRadius (l+1))
  ordered : a ≤ b
  radius : Real.exp b ≤ R
  depth : 1+|Real.log (Real.exp (r.logRadius p)/R)| ≤ H*(1+Real.log v.p.i.length)

def SmallSegment (p l : ℕ) (a b f z₁ c K : ℝ) : Prop :=
  ∀ j ∈ Finset.Icc p l, ∀ x ∈ Icc a b,
    x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
    SmallPoints (supply P) (r.field j x) (Force.eighth x)
      (Real.exp x) v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K c

namespace Segment
variable {r d} {p l : ℕ} (h : Segment r p l a b R H)

include h

theorem layout (hh : 1 ≤ H) (hl : 1 ≤ v.p.i.length) :
    Suffix.Layout (fun i => r.logRadius (p+i)) (l-p) R (stride q.setup) b v.p.i.length H := by
  refine ⟨h.depth,?_,?_,h.radius,stride_pos _,hl,hh⟩
  · intro j hj
    rw [← Nat.add_assoc]
    exact log_step r (j := p+j) (by have := h.last; omega)
  · rw [Nat.add_sub_of_le h.indices]
    exact h.stop.1

theorem sum (hh : 1 ≤ H) (hc : 0 < C) (hl : 1 ≤ v.p.i.length)
    (rates : Prices r d H C (J+1) f z₁ c K)
    (hstop : b ≤ d.stop) (hs : SmallSegment r p l a b f z₁ c K) {D : ℝ}
    (htotal : ∀ (X : ℕ → Space Ω → ℝ) (Y : Space Ω → ℝ),
      (∀ i < l-p, (supply P).real {z | price (C+C) v.p.i.length
        (Real.exp (r.logRadius (p+(i+1)))/R) < |X (i+1) z-X i z|} ≤
          5*Real.exp (-((J+1)*v.p.i.length))) →
      (supply P).real {z | price (C+C) v.p.i.length (Real.exp b/R) < |Y z-X (l-p) z|} ≤
        5*Real.exp (-((J+1)*v.p.i.length)) →
      (supply P).real {z | D*envelope v.p.i.length η 8 < |Y z-X 0 z|} ≤
        Real.exp (-(J*v.p.i.length))) :
    (supply P).real {z | D*envelope v.p.i.length η 8 <
      |reading r d l b z - reading r d p a z|} ≤ Real.exp (-(J*v.p.i.length)) := by
  let X (i : ℕ) := reading r d (p+i) (max a (r.logRadius (p+i)))
  let Y := reading r d l b
  have he : X 0 = reading r d p a := by unfold X; rw [Nat.add_zero,max_eq_left h.start.1]
  have hr := h.layout hh hl
  have hp := h.indices
  have hl' := h.last
  rw [← he]
  apply htotal X Y
  · intro i hi
    have hj : p+i < l := by omega
    have hj' : p+i < r.k := hj.trans_le hl'
    have h₁ := (hr.limits (i+1) hi)
    rw [← Nat.add_assoc] at h₁
    have h₂ : a ≤ r.logRadius (p+i+1) :=
      h.start.2.trans (log_order r (by omega) (by omega))
    have ha : max a (r.logRadius (p+i)) ∈ Icc (r.logRadius (p+i)) (r.logRadius (p+i+1)) :=
      ⟨le_max_right _ _,max_le h₂ (r.ordered _ hj'.le)⟩
    have h₃ : SmallArc r (p+i) (max a (r.logRadius (p+i))) (r.logRadius (p+i+1)) f z₁ c K := by
      intro x hx
      exact hs _ (Finset.mem_Icc.mpr ⟨by omega,hj.le⟩) x
        ⟨(le_max_left _ _).trans hx.1,hx.2.trans h₁.2⟩ ⟨ha.1.trans hx.1,hx.2⟩
    unfold X
    rw [← Nat.add_assoc,max_eq_right h₂]
    exact rates.step r d hj' ha ((Real.exp_le_exp.mpr h₁.2).trans h.radius)
      (h₁.2.trans hstop) (hr.logs h₁.1 h₁.2) h₃
  · unfold X Y
    rw [Nat.add_sub_of_le hp]
    have h₁ : max a (r.logRadius l) ≤ b := max_le h.ordered h.stop.1
    have h₂ := Icc_subset_Icc (le_max_right a (r.logRadius l)) h.stop.2
    have h₃ : SmallArc r l (max a (r.logRadius l)) b f z₁ c K := by
      intro x hx
      exact hs _ (Finset.mem_Icc.mpr ⟨hp,le_rfl⟩) x
        ⟨(le_max_left _ _).trans hx.1,hx.2⟩ (h₂ hx)
    have h₄ : b-max a (r.logRadius l) ≤ 1 :=
      (sub_le_sub h.stop.2 (le_max_right _ _)).trans (duration r hl')
    have h₅ := rates.arc hl' h₂ h₁ h₄ h.radius hstop
      (hr.logs (h.start.1.trans h.ordered) le_rfl) h₃
    refine (measureReal_mono ?_).trans (h₅.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
    exact fun _ hz => lt_of_le_of_lt (price_mono (le_add_of_nonneg_right hc.le)
      (div_pos (Real.exp_pos _) hr.pos)) hz

end Segment


end

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {L B T H J f z₁ c : ℝ}

theorem tested_path (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 ≤ J) :
    ∃ K D N₀ : ℝ, 0 < K ∧ 0 < D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) {R : ℝ} (d : Probe R T) {p l : ℕ} {a b η : ℝ},
        Segment r p l a b R H → b ≤ d.stop → SmallSegment r p l a b f z₁ c K →
        Real.exp b/R ≤ η → η ≤ 1 →
        (supply P).real {z | D*envelope v.p.i.length η 8 <
          |reading r d l b z - reading r d p a z|} ≤ Real.exp (-(J*v.p.i.length)) := by
  obtain ⟨K,C,N₁,hK,hC,h₁⟩ := prices W φ m h hl hb hz₁ hu ha hf htest hH
    (show 0 < J+1 by positivity)
  obtain ⟨D,hD,h₂⟩ := Suffix.total (μ := supply P) (add_pos hC hC) hH (stride_pos q.setup) J
  obtain ⟨N₂,hN⟩ := eventually_atTop.1 (h₂.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨K,D,max N₁ N₂,hK,hD,?_⟩
  intro s v ho hlen r R d p l a b η seg hstop hsmall hη hu'
  obtain ⟨ht,hL⟩ := hN _ (le_of_max_le_right hlen)
  exact seg.sum hH hC hL (h₁ ho (le_of_max_le_left hlen) r d) hstop hsmall
    (fun X Y => ht (seg.layout hH hL) X Y hη hu')


end Critical.Shield.Alarm.OffBall.Source.Scan


