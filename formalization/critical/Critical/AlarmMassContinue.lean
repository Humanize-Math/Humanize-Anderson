import Critical.AlarmMassJumpWindow

/-! Continuation on the actual prefix. A positive macroscopic
margin makes all incoming variances admissible, including when
there are no earlier jumps before the retained scale. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

theorem Mass.margins {β A n H K x y t : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (hn : 0 < n)
    (hu : 600/β ≤ n) (ha : 2 ≤ A) (ha' : A ≤ 100) (hy : 0 < y)
    (hx : A/y^2 = 1+x) (hx' : x ≤ 1) (hm : β/3 ≤ 1+x-t/n)
    (hh : (5+K)*H ≤ β/2400) :
    1/(2*n)+(5+K)*(H/n) ≤ y^2/n ∧
    A+A/(1/(2*n))^2*((5+K)*(H/n)) ≤ A/(y^2/n)-t := by
  have hh' : 1 ≤ y^2 := by
    have hg := (div_le_iff₀ (sq_pos_of_pos hy)).mp
      (hx.trans_le (show 1+x ≤ 2 by linarith only [hx']))
    linarith only [ha,hg]
  constructor
  · rw [show 1/(2*n)+(5+K)*(H/n) = (1/2+(5+K)*H)/n by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith only [hh,hh',hb']) hn.le
  · have hl : A/n ≤ β/6 := by
      rw [div_le_div_iff₀ hn (by norm_num)]
      linarith only [ha',(div_le_iff₀ hb).mp hu]
    have hr : 4*A*((5+K)*H) ≤ β/6 := by
      refine (mul_le_mul_of_nonneg_left hh (by linarith only [ha] : 0 ≤ 4*A)).trans ?_
      linarith only [mul_le_mul_of_nonneg_right ha' hb.le]
    apply (div_le_div_iff_of_pos_right hn).mp
    rw [show (A+A/(1/(2*n))^2*((5+K)*(H/n)))/n = A/n+4*A*((5+K)*H) by
      field_simp; ring,sub_div,show A/(y^2/n)/n = A/y^2 by field_simp; ring,hx]
    linarith only [hl,hr,hm]

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

theorem Course.Origin.clock {p : Course (Space Ω) m} (h : p.Origin W φ L B) :
    |p.x| ≤ 2*β/1000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hz,he⟩ := h
  rw [he]
  exact hz

namespace Visit.Retained
variable (r : v.Retained) (h : v.p.Origin W φ L B) {G : KineticMatrix}

theorem strength_clock (hx : v.p.x = v.p.i.y*Real.sqrt G.det/v.p.i.length-1) :
    coefficient G / v.p.i.strength^2 = 1 + v.p.x := by
  have hl := v.p.i.length_pos
  have hp := v.p.i.coupling_pos
  rw [hx,coefficient,Cutoff.y]
  field_simp
  ring

def Bulk (A H : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Pairings (law P : Measure (Space Ω)) (r.field j x) v.p.a x A
      (r.profile j x) (r.allowance H x)

include h in
theorem continuation {H : ℝ} (ha : 2 ≤ coefficient G) (ha' : coefficient G ≤ 100)
    (hx : v.p.x = v.p.i.y*Real.sqrt G.det/v.p.i.length-1)
    (hu : 600/β ≤ v.p.i.length) (hh : (5+q.setup.loss.K)*H ≤ β/2400)
    (h₀ : r.First h (H/v.p.i.length))
    (hj : ∀ j, ∀ hj : j < r.k, r.profile j (r.logRadius (j+1)) ≤ 1 →
      Change (law P : Measure (Space Ω)) (r.X j (r.logRadius (j+1)))
        (r.inserted h hj) (H/v.p.i.length/v.p.i.length))
    (hs : r.Bulk (coefficient G) (H/v.p.i.length)) :
    (r.dynamics (coefficient G) h).run.Costs (H/v.p.i.length) v.p.i.length := by
  have hl := v.p.i.length_pos
  have hm := (h.regular.margin v.j v.inside).1
  change β/3 ≤ 1+v.p.x-elapsed v.p.i v.p.τ v.time at hm
  have hn := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 20)
    (Real.log_nonneg h.regular.large.le)) hl.le
  have hp : β/3 ≤ 1+v.p.x-(r.logRadius (r.k+1)-r.logRadius 0)/v.p.i.length := by
    rw [r.shift]
    linarith only [hm,hn]
  have hx' : v.p.x ≤ 1 := by linarith only [q.short,(abs_le.mp h.clock).2]
  obtain ⟨hb,hc⟩ := margins q.setup.beta q.short hl hu ha ha' v.p.i.coupling_pos
    (strength_clock hx) hx' hp hh
  have h₁ := r.initial h (r.first_square h h₀)
  refine Mass.Run.enter _ (by linarith only [ha]) (by positivity) hl ?_ ?_ hb ?_ h₁ ?_ ?_
  · change r.logRadius (r.k+1)-r.logRadius 0 ≤ 2*v.p.i.length
    rw [← div_le_iff₀ hl,r.shift]
    linarith only [hm,hn,(abs_le.mp h.clock).2,q.beta]
  · have hk : r.k + 1 ≤ v.p.r.k := r.prior.trans_lt v.inside
    exact (Nat.cast_le.mpr hk).trans (v.p.r.count.trans
      (mul_le_mul_of_nonneg_left h.start.low q.setup.loss.pos.le))
  · exact hc.trans_eq (by rw [sub_sub_eq_add_sub]; rfl)
  · intro j hj' hq
    change j < r.k+1 at hj'
    rcases (Nat.le_of_lt_succ hj').eq_or_lt with he|hl'
    · subst j
      rw [Dynamics.last_jump]
      exact div_nonneg ((abs_nonneg _).trans h₁) hl.le
    · exact r.insertion h hl' (hj j hl' hq)
  · intro j hj' x hx'
    have hj₁ : j ≤ r.k := Nat.le_of_lt_succ hj'
    apply r.remainder h hj₁ hx'
    have hw := h.bounded j ((hj₁.trans r.prior).trans v.inside.le)
    have h₃ := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
    have h₄ := r.bound_field h.regular hj₁ h₃ hw hx'
    obtain ⟨z,_⟩ := (Filter.Eventually.of_forall (f := ae (law P : Measure (Space Ω)))
      (fun _ => trivial)).exists
    exact ⟨_,_,(hs j hj₁ x hx').slots (r.measurable_field h.regular hj₁ hx' _)
      ((norm_nonneg _).trans (h₄ z)) h₄⟩

end Visit.Retained
end Critical.Shield.Alarm
