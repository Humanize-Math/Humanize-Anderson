import Critical.AlarmMeanJump
import Critical.AlarmMassRandom

/-! The projected-mean jump cost is uniform even though the
unscaled expected increment can be large. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}

theorem Course.Born.mean_jump (h : p.Born W φ L B c) (hk : Slope (10*q.setup.δ) κ)
    (hj : j+1 < p.r.k) (hπ : 2*Real.pi*crossRadius p.r j ≤ 1)
    (hJ : 0 ≤ J) (ha : ∀ l, (supply P).real (p.site j l).event ≤ J)
    {T : Space Ω → ℝ} (hT : p.Inserted j T) :
    (crossRadius p.r j)^2 * |∫ z, T z ∂(supply P)| ≤ jumpSize q.setup κ*(2*4+1)^4*J := by
  obtain ⟨N,i,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let y := original W φ i B c d
  let u := m.data W φ i r j
  obtain ⟨b⟩ := crossing i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj hk hπ
  have ht (z) : T z = b.observed W φ z := by
    obtain ⟨e,f,he,hf,hz⟩ := hT z
    have h₀ : (b.pre (u z)).U =
        (m.prior W r a hn y j).V z := by
      rw [b.before]
      unfold u
      suffices hh : ∀ l ≤ j, (m.startAt i r B c d a hn j l).V (m.data W φ i r j z) =
          (m.prior W r a hn y l).V z from hh j le_rfl
      rintro (_|l) hl
      · rfl
      · exact m.same_potential W φ i r B c d a hn j z l (Nat.le_of_succ_le hl)
          (fun _ => true)
    have h₄ : (b.post (u z)).U =
        (m.prior W r a hn y (j+1)).V z := by
      rw [b.after]
      exact m.same_potential W φ i r B c d a hn j z j le_rfl (fun _ => true)
    exact hz.trans (face_congr (he.trans h₄.symm) (hf.trans h₀.symm))
  simp_rw [ht]
  exact b.observed_first W φ hJ (fun k =>
    (measureReal_mono (m.alarms W r a hn y j k)).trans (ha k))

namespace Visit.Retained

def level (r : v.Retained) (j : ℕ) (x : ℝ) :=
  radiusTime x * ∫ z, r.X j x z ∂(law P : Measure (Space Ω))

theorem mean_cost (r : v.Retained) (h : v.p.Origin W φ L B)
    (hk : Slope (10*q.setup.δ) κ) (hj : j < r.k) (hπ : 2*Real.pi*crossRadius v.p.r j ≤ 1) :
    |r.level (j+1) (r.logRadius (j+1))-r.level j (r.logRadius (j+1))| ≤
      jumpSize q.setup κ*(2*4+1)^4*Real.exp (-(β/2)*v.p.i.length) := by
  obtain ⟨_,hb⟩ := h.born
  have hj' : j < v.j := hj.trans_le r.prior
  have h₁ := (r.x_square h hj (r.outgoing hj)).integrable (by norm_num)
  have h₂ := (r.x_square h hj.le (r.incoming hj)).integrable (by norm_num)
  have hw : radiusTime (r.logRadius (j+1)) = (crossRadius v.p.r j)^2 := by
    rw [radiusTime,Visit.Retained.logRadius,if_pos (show j+1 ≤ r.k from hj),
      Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))]
  rw [level,level,← mul_sub,← integral_sub h₁ h₂,abs_mul,abs_of_pos (Mass.pos _),hw]
  simp_rw [r.inserted_eq h hj]
  refine hb.mean_jump hk (lt_of_le_of_lt hj' v.inside) hπ (Real.exp_pos _).le ?_
    (r.cross_form h hj)
  intro k
  exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (v.prior_cost h.regular j hj' k)).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

theorem mean_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained), v.p.Origin W φ L B → n = v.p.i.length → ∀ j, j < r.k →
      |r.level (j+1) (r.logRadius (j+1))-r.level j (r.logRadius (j+1))| ≤ 1/n^3 := by
  obtain ⟨κ,hk⟩ := slope (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta)))
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) (β/2)
    (half_pos q.setup.beta)).const_mul (jumpSize q.setup κ*(2*4+1)^4)
  simp only [mul_zero,Real.rpow_natCast] at he
  filter_upwards [ht.eventually (eventually_ge_atTop (2*Real.pi)),
    he.eventually (ge_mem_nhds zero_lt_one)] with n hπ he'
  intro scope v r h h₀ j hj
  subst n
  let i := v.p.i
  have hi := i.length_pos
  have h₁ : 2*Real.pi*crossRadius v.p.r j ≤ 1 := by
    have hu : crossRadius v.p.r j ≤ Real.exp (-(β/2*i.length)) := by
      refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [crossRadius,Real.sq_sqrt (v.p.r.pos _).le,sq (Real.exp _),← Real.exp_add]
      exact (v.p.r.last (j+1) (le_trans (hj.trans_le r.prior) v.inside.le)).trans
        (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h.high q.setup.beta.le] : -2*β*v.p.N ≤ -(β/2*i.length)+ -(β/2*i.length)))
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact hπ
  refine (r.mean_cost h hk hj h₁).trans ((le_div_iff₀ (pow_pos hi 3)).mpr ?_)
  rw [mul_assoc,mul_comm (Real.exp _)]
  exact he'

end Visit.Retained
end Critical.Shield.Alarm
