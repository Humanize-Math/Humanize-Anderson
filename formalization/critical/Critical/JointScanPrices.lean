import Critical.JointScanArcs

/-! Charges on the extended mesh. The ratio is geometric up to the
last arc, whose duration is only bounded above. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {R T H J C f z₁ c K : ℝ} (d : Probe R T)

def SmallArc (j : ℕ) (a b f z₁ c K : ℝ) : Prop :=
  ∀ x ∈ Icc a b, SmallPoints (supply P) (r.field j x) (Force.eighth x)
    (Real.exp x) v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K c

structure Prices (H C J f z₁ c K : ℝ) : Prop where
  arc : ∀ {j}, j ≤ r.k →
    ∀ {a b : ℝ}, Icc a b ⊆ Icc (r.logRadius j) (r.logRadius (j+1)) →
    a ≤ b → b-a ≤ 1 → Real.exp b ≤ R → b ≤ d.stop →
    1+|Real.log (Real.exp b/R)| ≤ H*(1+Real.log v.p.i.length) →
    SmallArc r j a b f z₁ c K →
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
      ∀ (r : Track v) {R : ℝ} (d : Probe R T), Prices r d H C J f z₁ c K := by
  obtain ⟨K,U,N₁,hK,hU,h₁⟩ := points W φ m h hl hb hz₁ hu ha hf htest
  obtain ⟨V,N₂,hV,h₂⟩ := jumps W φ m h hl hb htest 8
  obtain ⟨D,N₃,hD,h₃⟩ := drift_cost (L := L) (B := B) W φ m htest
  let A := U+V+D+2*H
  have hh : 0 < H := zero_lt_one.trans_le hH
  have hu' : 0 < U := zero_lt_one.trans_le hU
  have hv : 0 < V := zero_lt_one.trans_le hV
  have hA : 0 < A := by unfold A; positivity
  have hh' : H ≤ A/2 := by unfold A; linarith
  obtain ⟨N₄,h₄⟩ := eventually_atTop.1 ((arc_charge (μ := supply P) hA hj.le).and
    ((Colored.bound (μ := supply P) hA hj 8).and (eventually_ge_atTop (1:ℝ))))
  let C := max (arcFactor A J) (Colored.coeff A J)
  refine ⟨K,C,max (max N₁ N₂) (max N₃ N₄),hK,
    lt_of_lt_of_le (arcFactor_pos hA hj.le) (le_max_left _ _),?_⟩
  intro s v ho hlen r R d
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp (le_of_max_le_left hlen)
  obtain ⟨hn₃,hn₄⟩ := max_le_iff.mp (le_of_max_le_right hlen)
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
      exact (h₃ ho hn₃ r j hj t (hab ht) ht' d (ht.2.trans hstop) z).trans (div_le_div_of_nonneg_right
        (by unfold A; linarith) (sq_nonneg _))
    · intro t ht
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      change Nonempty (Colored _ _ _ _ _ (drift r d j t))
      rw [drift_eq r d j (ht.2.trans hstop)]
      have hp := d.left t (ht.2.trans hstop)
      obtain ⟨g⟩ := h₁ ho hn₁ r j hj t (hab ht) (hsmall t ht) ht' _ hp
      exact ⟨g.inflate hu'.le (by unfold A; linarith) hL (by positivity)⟩
  · intro j hj b hR hstop hlog'
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    have he : crossRadius v.p.r j ≤ R := (jump_radius r hj).symm.le.trans hR
    have hp := d.left b hstop
    obtain ⟨g⟩ := h₂ ho hn₂ r j hj he _ hp
    rw [← place_jump r d ho hj hstop,← jump_radius r hj] at g
    refine (measureReal_mono ?_).trans (hjump hq (hlog'.trans
      (mul_le_mul_of_nonneg_right (hh'.trans (half_le_self hA.le)) (by positivity)))
      (g.inflate hv.le (by unfold A; linarith) hL hq))
    exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_right _ _) hq) hz


theorem log_step (hj : j < r.k) :
    r.logRadius (j+1) = r.logRadius j + stride q.setup := by
  have he := Collar.full_step v.p.r j ((Nat.succ_le_of_lt hj).trans_lt
    (r.prior.trans_lt v.inside))
  have hs := zero_lt_one.trans (Collar.ratio_large q.setup)
  unfold Track.logRadius
  change Real.log (Collar.radius _ _) = _
  rw [he,Collar.fullRadius,Real.log_mul hs.ne' (Real.sqrt_pos.mpr (v.p.r.pos j)).ne',add_comm]
  rfl

theorem duration (hj : j ≤ r.k) : r.logRadius (j+1)-r.logRadius j ≤ 1 := by
  let a := Real.sqrt (v.p.r.t j)
  have ha : 0 < a := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hi := r.interval (right_mem_Icc.mpr (r.ordered _ hj))
  have he := (Real.le_sqrt_of_sq_le hi.2).trans (Collar.radius_bounds v.p.r j hj').1
  have he' : Real.exp (r.logRadius (j+1)) ≤ 2*a :=
    he.trans (mul_le_mul_of_nonneg_right (Collar.ratio_small _) ha.le)
  have hm := Real.log_le_log (Real.exp_pos _) he'
  rw [Real.log_exp,Real.log_mul (by norm_num) ha.ne'] at hm
  have hh : r.logRadius j = Real.log a := rfl
  rw [hh]
  linarith only [hm,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem log_order {i j : ℕ} (h : i ≤ j) (hj : j ≤ r.k+1) : r.logRadius i ≤ r.logRadius j := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (r.ordered k (Nat.le_of_succ_le_succ hj))

theorem Prices.step (h : Prices r d H C J f z₁ c K)
    {a : ℝ} (hj : j < r.k) (ha : a ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (hb : Real.exp (r.logRadius (j+1)) ≤ R) (hstop : r.logRadius (j+1) ≤ d.stop)
    (hl : 1+|Real.log (Real.exp (r.logRadius (j+1))/R)| ≤ H*(1+Real.log v.p.i.length))
    (hs : SmallArc r j a (r.logRadius (j+1)) f z₁ c K) :
    let b := r.logRadius (j+1)
    (supply P).real {z | price (C+C) v.p.i.length (Real.exp b/R) <
      |reading r d (j+1) b z - reading r d j a z|} ≤ 5*Real.exp (-(J*v.p.i.length)) := by
  intro b
  have h₁ := h.arc hj.le (Icc_subset_Icc ha.1 le_rfl) ha.2
    ((sub_le_sub_left ha.1 _).trans (duration r hj.le)) hb hstop hl hs
  have h₂ := h.jump hj hb hstop hl
  have hu := (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
  refine (measureReal_mono ?_).trans (hu.trans_eq (by ring))
  intro z hz
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp (show ¬ (_ ∨ _) from hn)
  simp only [Set.mem_setOf_eq,← price_sum] at hz
  apply not_lt_of_ge _ hz
  exact (abs_sub_le _ (reading r d j b z) _).trans (add_le_add (le_of_not_gt hr) (le_of_not_gt hl))


end Critical.Shield.Alarm.OffBall.Source.Scan


