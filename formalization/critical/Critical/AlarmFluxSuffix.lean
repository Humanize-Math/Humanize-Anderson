import Critical.AlarmFluxPrices
import Critical.JointScanSuffix

/-! Summing marked increments from the start of any partial
segment to its last mixed-radius test. No jump at the visited
decision is included. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
section
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {R T H J C f z₁ c K a b η : ℝ} {d : Scan.Probe R T}
    {r : Scan.Track v} {p l : ℕ}

theorem sum (h : Scan.Segment r p l a b R H) (hh : 1 ≤ H) (hc : 0 < C) (hl : 1 ≤ v.p.i.length)
    (rates : Prices r d H C (J+1) f z₁ c K)
    (hstop : b ≤ d.stop) (hs : Scan.SmallSegment r p l a b f z₁ c K) {D : ℝ}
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
      h.start.2.trans (Scan.log_order r (by omega) (by omega))
    have ha : max a (r.logRadius (p+i)) ∈ Icc (r.logRadius (p+i)) (r.logRadius (p+i+1)) :=
      ⟨le_max_right _ _,max_le h₂ (r.ordered _ hj'.le)⟩
    have h₃ : Scan.SmallArc r (p+i) (max a (r.logRadius (p+i))) (r.logRadius (p+i+1)) f z₁ c K := by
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
    have h₃ : Scan.SmallArc r l (max a (r.logRadius l)) b f z₁ c K := by
      intro x hx
      exact hs _ (Finset.mem_Icc.mpr ⟨hp,le_rfl⟩) x
        ⟨(le_max_left _ _).trans hx.1,hx.2⟩ (h₂ hx)
    have h₄ : b-max a (r.logRadius l) ≤ 1 :=
      (sub_le_sub h.stop.2 (le_max_right _ _)).trans (Scan.duration r hl')
    have h₅ := rates.arc hl' h₂ h₁ h₄ h.radius hstop
      (hr.logs (h.start.1.trans h.ordered) le_rfl) h₃
    refine (measureReal_mono ?_).trans (h₅.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
    exact fun _ hz => lt_of_le_of_lt (price_mono (le_add_of_nonneg_right hc.le)
      (div_pos (Real.exp_pos _) hr.pos)) hz



end

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {L B T H J f z₁ c : ℝ}

theorem tested_path (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 ≤ J) :
    ∃ K D N₀ : ℝ, 0 < K ∧ 0 < D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) {R : ℝ} (d : Scan.Probe R T) {p l : ℕ} {a b η : ℝ},
        Scan.Segment r p l a b R H → b ≤ d.stop → Scan.SmallSegment r p l a b f z₁ c K →
        Real.exp b/R ≤ η → η ≤ 1 →
        (supply P).real {z | D*envelope v.p.i.length η 8 <
          |reading r d l b z - reading r d p a z|} ≤ Real.exp (-(J*v.p.i.length)) := by
  obtain ⟨K,C,N₁,hK,hC,h₁⟩ := Mark.prices W φ m h hl hb hz₁ hu ha hf htest hH
    (show 0 < J+1 by positivity)
  obtain ⟨D,hD,h₂⟩ := Suffix.total (μ := supply P) (add_pos hC hC) hH (stride_pos q.setup) J
  obtain ⟨N₂,hN⟩ := eventually_atTop.1 (h₂.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨K,D,max N₁ N₂,hK,hD,?_⟩
  intro s v ho hlen r R d p l a b η seg hstop hsmall hη hu'
  obtain ⟨ht,hL⟩ := hN _ (le_of_max_le_right hlen)
  exact Mark.sum seg hH hC hL (h₁ ho (le_of_max_le_left hlen) r d) hstop hsmall
    (fun X Y => ht (seg.layout hH hL) X Y hη hu')


end Critical.Shield.Alarm.OffBall.Source.Mark

