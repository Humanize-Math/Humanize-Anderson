import Critical.JointOffCharge

/-! Uniform centered increment estimate. The scalar small thresholds
are needed for the continuous pieces only. Every insertion strictly
before the retained endpoint uses the actual activation event. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : v.Retained) {j : ℕ} {x : ℝ}

variable {R T H J C f z₁ c K : ℝ} (d : Probe R T)

def SmallArc (j : ℕ) (a b f z₁ c K : ℝ) : Prop :=
  ∀ x ∈ Icc a b, SmallPoints (supply P) (r.field j x) (Force.eighth x)
    (Real.exp x) v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K c

structure Prices (H C J f z₁ c K : ℝ) : Prop where
  arc : ∀ {j}, j ≤ r.k →
    ∀ {a b : ℝ}, Icc a b ⊆ Icc (r.logRadius j) (r.logRadius (j+1)) →
    a ≤ b → b-a ≤ 1 → Real.exp b ≤ R →
    1+|Real.log (Real.exp b/R)| ≤ H*(1+Real.log v.p.i.length) →
    SmallArc r j a b f z₁ c K →
    (supply P).real {z | price C v.p.i.length (Real.exp b/R) <
      |reading r d j b z - reading r d j a z|} ≤ Real.exp (-(J*v.p.i.length))
  jump : ∀ {j}, j < r.k →
    let b := r.logRadius (j+1)
    Real.exp b ≤ R →
    1+|Real.log (Real.exp b/R)| ≤ H*(1+Real.log v.p.i.length) →
    (supply P).real {z | price C v.p.i.length (Real.exp b/R) <
      |reading r d (j+1) b z - reading r d j b z|} ≤ 4*Real.exp (-(J*v.p.i.length))

theorem prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 < J) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 0 < C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) {R : ℝ} (d : Probe R T), Prices r d H C J f z₁ c K := by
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
  · intro j hj a b hab hl' hd hR hlog' hsmall
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    obtain ⟨⟨u⟩,⟨w⟩,hderiv⟩ := path_moments r d ho hj hab
    refine (measureReal_mono ?_).trans (harc hl' hd hr
      (hlog'.trans (mul_le_mul_of_nonneg_right hh' (by positivity))) u w hderiv ?_ ?_)
    · exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_left _ _) hq) hz
    · intro t ht z
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      exact (h₃ ho hn₃ r j hj t (hab ht) ht' d z).trans (div_le_div_of_nonneg_right
        (by unfold A; linarith) (sq_nonneg _))
    · intro t ht
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      change Nonempty (Colored _ _ _ _ _ (drift r d j t))
      rw [drift_eq r d j ht']
      have hp := d.left (radiusTime t/8) ⟨(Force.eighth t).le,
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ht' 2) (by norm_num)⟩
      obtain ⟨g⟩ := h₁ ho hn₁ r j hj t (hab ht) (hsmall t ht) ht' _ hp
      exact ⟨g.inflate hu'.le (by unfold A; linarith) hL (by positivity)⟩
  · intro j hj b hR hlog'
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    have he : crossRadius v.p.r j ≤ R := (jump_radius r hj).symm.le.trans hR
    have hp := d.left (radiusTime b/8) ⟨(Force.eighth b).le,
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hR 2) (by norm_num)⟩
    obtain ⟨g⟩ := h₂ ho hn₂ r j hj he _ hp
    rw [← place_jump r d ho hj he,← jump_radius r hj] at g
    refine (measureReal_mono ?_).trans (hjump hq (hlog'.trans
      (mul_le_mul_of_nonneg_right (hh'.trans (half_le_self hA.le)) (by positivity)))
      (g.inflate hv.le (by unfold A; linarith) hL hq))
    exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_right _ _) hq) hz

end Critical.Shield.Alarm.OffBall.Source
