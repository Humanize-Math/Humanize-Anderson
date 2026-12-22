import Critical.AlarmMassStop
import Critical.AlarmMassUniform

/-! The two random contractions are needed only while the
rescaled incoming variance stays below 1200/β. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

theorem Mass.strict_margin {β A n H K x y t : ℝ} (hb : 0 < β) (hn : 0 < n)
    (ha : 2 ≤ A) (ha' : A ≤ 100) (hy : 0 < y)
    (hx : A/y^2 = 1+x) (hm : β/3 ≤ 1+x-t/n)
    (hh : (5+K)*H ≤ β/2400) :
    A/(1200/β/n)+A/(1/(2*n))^2*((5+K)*(H/n)) < A/(y^2/n)-t := by
  have hr : 4*A*((5+K)*H) ≤ β/6 := by
    refine (mul_le_mul_of_nonneg_left hh (by linarith only [ha] : 0 ≤ 4*A)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ha' hb.le]
  apply (div_lt_div_iff_of_pos_right hn).mp
  rw [show (A/(1200/β/n)+A/(1/(2*n))^2*((5+K)*(H/n)))/n =
    A*β/1200+4*A*((5+K)*H) by field_simp; ring,sub_div,
    show A/(y^2/n)/n = A/y^2 by field_simp; ring,hx]
  linarith only [hr,hm,mul_le_mul_of_nonneg_right ha' hb.le,hb]

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained) (h : v.p.Origin W φ L B) {G : KineticMatrix}

def Guarded (A H : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    r.profile j x ≤ 1200/β/v.p.i.length →
    Pairings (law P : Measure (Space Ω)) (r.field j x) v.p.a x A
      (r.profile j x) (r.allowance H x)

include h in
theorem provisional {H : ℝ} (ha : 2 ≤ coefficient G) (ha' : coefficient G ≤ 100)
    (hx : v.p.x = v.p.i.y*Real.sqrt G.det/v.p.i.length-1)
    (hu : 1200/β ≤ v.p.i.length) (hh : (5+q.setup.loss.K)*H ≤ β/2400)
    (h₀ : r.First h (H/v.p.i.length))
    (hj : ∀ j, ∀ hj : j < r.k, r.profile j (r.logRadius (j+1)) ≤ 1 →
      Change (law P : Measure (Space Ω)) (r.X j (r.logRadius (j+1)))
        (r.inserted h hj) (H/v.p.i.length/v.p.i.length))
    (hs : r.Guarded (coefficient G) (H/v.p.i.length)) :
    r.Bulk (coefficient G) (H/v.p.i.length) := by
  have hl := v.p.i.length_pos
  have hm := (h.regular.margin v.j v.inside).1
  change β/3 ≤ 1+v.p.x-elapsed v.p.i v.p.τ v.time at hm
  have hn := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 20)
    (Real.log_nonneg h.regular.large.le)) hl.le
  have hp : β/3 ≤ 1+v.p.x-(r.logRadius (r.k+1)-r.logRadius 0)/v.p.i.length := by
    rw [r.shift]
    linarith only [hm,hn]
  have hx' : v.p.x ≤ 1 := by linarith only [q.short,(abs_le.mp h.clock).2]
  have hβ := q.setup.beta
  have hu' : 600/β ≤ v.p.i.length :=
    (div_le_div_of_nonneg_right (by norm_num) hβ.le).trans hu
  have hb := (margins hβ q.short hl hu' ha ha' v.p.i.coupling_pos
    (strength_clock hx) hx' hp hh).1
  have hc := strict_margin hβ hl ha ha' v.p.i.coupling_pos (strength_clock hx) hp hh
  have h₁ := r.initial h (r.first_square h h₀)
  intro j hj' t ht
  apply hs _ hj' _ ht
  refine le_of_lt (Mass.Run.protect (r.dynamics (coefficient G) h).run
    (by linarith only [ha]) (by positivity) hl ?_ ?_ (by positivity)
    ((div_le_one hl).mpr hu) hb ?_ h₁ ?_ ?_ j (Nat.lt_succ_of_le hj') t ht)
  · change r.logRadius (r.k+1)-r.logRadius 0 ≤ 2*v.p.i.length
    rw [← div_le_iff₀ hl,r.shift]
    linarith only [hm,hn,(abs_le.mp h.clock).2,q.beta]
  · have hk : r.k + 1 ≤ v.p.r.k := r.prior.trans_lt v.inside
    exact (Nat.cast_le.mpr hk).trans (v.p.r.count.trans
      (mul_le_mul_of_nonneg_left h.start.low q.setup.loss.pos.le))
  · exact hc.trans_eq (by rw [sub_sub_eq_add_sub]; rfl)
  · intro l hl' hq
    change l < r.k+1 at hl'
    rcases (Nat.le_of_lt_succ hl').eq_or_lt with he|hl'
    · subst l
      rw [Dynamics.last_jump]
      exact div_nonneg ((abs_nonneg _).trans h₁) hl.le
    · exact r.insertion h hl' (hj l hl' hq)
  · intro l hl' x hx' hm'
    have hj₁ : l ≤ r.k := Nat.le_of_lt_succ hl'
    apply r.remainder h hj₁ hx'
    have hw := h.bounded l ((hj₁.trans r.prior).trans v.inside.le)
    have h₃ := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
    have h₄ := r.bound_field h.regular hj₁ h₃ hw hx'
    obtain ⟨z,_⟩ := (Filter.Eventually.of_forall (f := ae (law P : Measure (Space Ω)))
      (fun _ => trivial)).exists
    exact ⟨_,_,(hs l hj₁ x hx' hm').slots (r.measurable_field h.regular hj₁ hx' _)
      ((norm_nonneg _).trans (h₄ z)) h₄⟩

end Visit.Retained
end Critical.Shield.Alarm
