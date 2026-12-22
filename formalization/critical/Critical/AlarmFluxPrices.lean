import Critical.AlarmFluxProbe
import Critical.AlarmFluxPrice
import Critical.JointScanPrices

/-! Charges for all arcs and jumps of a marked scan with rough
point control only for the unmarked field. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

variable (r : Scan.Track v) {R T H J C f z₁ c K : ℝ} (d : Scan.Probe R T)

structure Prices (H C J f z₁ c K : ℝ) : Prop where
  arc : ∀ {j}, j ≤ r.k →
    ∀ {a b : ℝ}, Icc a b ⊆ Icc (r.logRadius j) (r.logRadius (j+1)) →
    a ≤ b → b-a ≤ 1 → Real.exp b ≤ R → b ≤ d.stop →
    1+|Real.log (Real.exp b/R)| ≤ H*(1+Real.log v.p.i.length) →
    Scan.SmallArc r j a b f z₁ c K →
    (supply P).real {z | price C v.p.i.length (Real.exp b/R) <
      |reading r d j b z - reading r d j a z|} ≤ Real.exp (-(J*v.p.i.length))
  jump : ∀ {j}, j < r.k →
    let b := r.logRadius (j+1)
    Real.exp b ≤ R → b ≤ d.stop →
    1+|Real.log (Real.exp b/R)| ≤ H*(1+Real.log v.p.i.length) →
    (supply P).real {z | price C v.p.i.length (Real.exp b/R) <
      |reading r d (j+1) b z - reading r d j b z|} ≤ 4*Real.exp (-(J*v.p.i.length))

theorem prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 < J) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 0 < C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) {R : ℝ} (d : Scan.Probe R T), Prices r d H C J f z₁ c K := by
  obtain ⟨K,U,D,N₁,hK,hU,hD,h₁⟩ := Mark.points W φ m h hl hb hz₁ hu ha hf htest
  obtain ⟨V,N₂,hV,h₂⟩ := Mark.jumps W φ m h hl hb htest
  let A := U+V+D+2*H
  have hh : 0 < H := zero_lt_one.trans_le hH
  have hu' : 0 < U := zero_lt_one.trans_le hU
  have hv : 0 < V := zero_lt_one.trans_le hV
  have hA : 0 < A := by unfold A; positivity
  have hh' : H ≤ A/2 := by unfold A; linarith
  obtain ⟨N₄,h₄⟩ := eventually_atTop.1 ((arc_charge (μ := supply P) hA hj.le).and
    ((Mark.charge (μ := supply P) hA hj).and (eventually_ge_atTop (1:ℝ))))
  let C := max (arcFactor A J) (Increment.marked A J)
  refine ⟨K,C,max (max N₁ N₂) N₄,hK,
    lt_of_lt_of_le (arcFactor_pos hA hj.le) (le_max_left _ _),?_⟩
  intro s v ho hlen r R d
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp (le_of_max_le_left hlen)
  have hn₄ := le_of_max_le_right hlen
  obtain ⟨harc,hjump,hL⟩ := h₄ _ hn₄
  have hlog := Real.log_nonneg hL
  constructor
  · intro j hj a b hab hl' hd hR hstop hlog' hsmall
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    obtain ⟨⟨u⟩,⟨w⟩,hderiv⟩ := path_moments r d ho hj hab
    refine (measureReal_mono ?_).trans (harc hl' hd hr
      (hlog'.trans (mul_le_mul_of_nonneg_right hh' (by positivity))) u w hderiv ?_ ?_)
    · exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_left _ _) hq) hz
    · intro t ht z
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      change |drift r d j t z| ≤ _
      rw [drift_eq r d j (ht.2.trans hstop)]
      have hp := d.left t (ht.2.trans hstop)
      refine (h₁ ho hn₁ r j hj t (hab ht) (hsmall t ht) ht' _ hp).2 z |>.trans ?_
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_of_le_one_right hD (pow_le_one₀ (by positivity) ((div_le_one hr).mpr ht'))).trans
        (by unfold A; linarith)
    · intro t ht
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      change Nonempty (Increment.Marked _ (drift r d j t) _ _ _ _)
      rw [drift_eq r d j (ht.2.trans hstop)]
      have hp := d.left t (ht.2.trans hstop)
      obtain ⟨g⟩ := (h₁ ho hn₁ r j hj t (hab ht) (hsmall t ht) ht' _ hp).1
      exact ⟨inflate g hu'.le (by unfold A; linarith) hL (by positivity)⟩
  · intro j hj b hR hstop hlog'
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    have he : crossRadius v.p.r j ≤ R := (Scan.jump_radius r hj).symm.le.trans hR
    have hp := d.left b hstop
    obtain ⟨g⟩ := h₂ ho hn₂ r j hj he _ hp
    rw [← place_jump r d ho hj hstop,← Scan.jump_radius r hj] at g
    refine (measureReal_mono ?_).trans (hjump hq (hlog'.trans
      (mul_le_mul_of_nonneg_right (hh'.trans (half_le_self hA.le)) (by positivity)))
      (inflate g hv.le (by unfold A; linarith) hL hq))
    exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_right _ _) hq) hz


theorem Prices.step (h : Prices r d H C J f z₁ c K)
    {a : ℝ} (hj : j < r.k) (ha : a ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (hb : Real.exp (r.logRadius (j+1)) ≤ R) (hstop : r.logRadius (j+1) ≤ d.stop)
    (hl : 1+|Real.log (Real.exp (r.logRadius (j+1))/R)| ≤ H*(1+Real.log v.p.i.length))
    (hs : Scan.SmallArc r j a (r.logRadius (j+1)) f z₁ c K) :
    let b := r.logRadius (j+1)
    (supply P).real {z | price (C+C) v.p.i.length (Real.exp b/R) <
      |reading r d (j+1) b z - reading r d j a z|} ≤ 5*Real.exp (-(J*v.p.i.length)) := by
  intro b
  have h₁ := h.arc hj.le (Icc_subset_Icc ha.1 le_rfl) ha.2
    ((sub_le_sub_left ha.1 _).trans (Scan.duration r hj.le)) hb hstop hl hs
  have h₂ := h.jump hj hb hstop hl
  have hu := (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
  refine (measureReal_mono ?_).trans (hu.trans_eq (by ring))
  intro z hz
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp (show ¬ (_ ∨ _) from hn)
  simp only [Set.mem_setOf_eq,← price_sum] at hz
  apply not_lt_of_ge _ hz
  exact (abs_sub_le _ (reading r d j b z) _).trans (add_le_add (le_of_not_gt hr) (le_of_not_gt hl))


end Critical.Shield.Alarm.OffBall.Source.Mark

