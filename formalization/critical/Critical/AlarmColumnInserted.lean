import Critical.AlarmColumnCalibration

/-! At the actual insertion radius the two columns use a single prefix
tape. The geometry constants do not depend on the layer index. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
local instance colInsertedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}



theorem Mass.response_eq {a : RealAxis.HeatSymbol} {d : Kinetic} {s δ : ℝ}
    {e f : Medium a d s δ} (he : e.U = f.U) : e.effective = f.effective := by
  ext1 u
  rw [e.act,f.act,he,state_congr he]

def Course.RealizedColumn (p : Course (Space Ω) m) (j : ℕ) (x : ℝ)
    (V : Space Ω → UnitTorusOperator) : Prop :=
  ∀ z, ∃ e : Medium p.a (p.pre 0).ref (radiusTime x) (10*q.setup.δ),
    e.U = (p.pre j).V z ∧ e.effective = V z

theorem Course.Born.column (h : p.Born W φ L B c)
    (hmv : MovingProbes m) (d₀ : Mass.Calibration q.setup (m.separation φ L B))
    (hj : j+1 < p.r.k) (hπ : 2*Real.pi*crossRadius p.r j ≤ 1)
    (hJ : 0 ≤ J) (ha : ∀ l, (supply P).real (p.site j l).event ≤ J)
    {x : ℝ} (hx : Real.exp x = crossRadius p.r j)
    {V U : Space Ω → UnitTorusOperator} (hV : Observable V) (hU : Observable U)
    (hv : p.RealizedColumn (j+1) x V) (hu : p.RealizedColumn j x U) :
    ColumnStep (supply P) V U x d₀.K d₀.E (d₀.F*p.i.length) d₀.α (d₀.K*J) := by
  unfold Course.RealizedColumn at hv hu
  rw [radiusTime,hx] at hv hu
  obtain ⟨N,i,ξ,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let y := original W φ i B c d
  let u := m.data W φ i r j
  have hn' : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    have hi : (0:ℕ) < ⌊i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast (show (1:ℕ) ≤ ⌊i.length⌋₊ from hi)
  obtain ⟨b⟩ := crossing i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj d₀.slope hπ
  have hj' : j < r.k := (Nat.lt_succ_self _).trans hj
  let w := crossRadius r j
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hw' : w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact r.unit _ hj.le⟩
  have hH : 8*m.separation φ L B*⌊i.length⌋₊ ≤ d₀.F*i.length/4 := by
    have hh := mul_le_mul_of_nonneg_right d₀.large i.length_pos.le
    have hl := mul_le_mul_of_nonneg_left (Nat.floor_le i.length_pos.le) (m.separation_pos φ L B).le
    linarith only [hh,hl]
  obtain ⟨h₁,h₂,h₃⟩ := jump_geometry (m := m) (r := r) φ start.hl start.hb hn' hj' hH
  have hh : w ≤ m.cellRadius r ⌊i.length⌋₊ j := by
    rw [cellRadius,add_mul,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (mul_pos m.dependency_pos hn).le hw.le)
  have hτ : Real.exp (-6*i.length) ≤ micro L B i :=
    (Real.exp_le_exp.mpr (by linarith only [start.low] :
      -6*i.length ≤ -6*N)).trans
      (micro_bottom start.hl start.hb start.bottom start.high)
  refine b.step (D := d₀.F*i.length) W φ hmv hn' hV hU ?_ ?_ hw (d₀.dual hw hw' hπ hG) hx hJ
    (fun k => (measureReal_mono (m.alarms W r a hn y j k)).trans (ha k))
    (mul_pos d₀.positive i.length_pos) ?_ ?_ d₀.size d₀.small (d₀.gain i.length_pos.le hτ)
  · intro z
    obtain ⟨e,he,hz⟩ := hv z
    have h₄ : (b.post (u z)).U =
        (m.prior W r a hn y (j+1)).V z := by
      rw [b.after]
      exact m.same_potential W φ i r B c d a hn j z j le_rfl (fun _ => true)
    exact hz.symm.trans (response_eq (he.trans h₄.symm))
  · intro z
    obtain ⟨e,he,hz⟩ := hu z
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
    exact hz.symm.trans (response_eq (he.trans h₀.symm))
  · unfold w at hh hw
    linarith only [h₂,h₃,hh,hw]
  · unfold w at hh hw
    linarith only [h₃,hh,hw]

namespace Visit.Retained

theorem mixed_steps (r : v.Retained) (h : v.p.Origin W φ L B)
    (hmv : MovingProbes m) (d₀ : Mass.Calibration q.setup (m.separation φ L B))
    (hπ : 2*Real.pi ≤ Real.exp (β/2*v.p.i.length)) :
    r.MixedSteps d₀.K d₀.E d₀.F d₀.α (β/2) := by
  intro j hj
  obtain ⟨_,hb⟩ := h.born
  have hj' : j < v.j := hj.trans_le r.prior
  let i := v.p.i
  have h₁ : 2*Real.pi*crossRadius v.p.r j ≤ 1 := by
    have hu : crossRadius v.p.r j ≤ Real.exp (-(β/2*i.length)) := by
      refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [crossRadius,Real.sq_sqrt (v.p.r.pos _).le,sq (Real.exp _),← Real.exp_add]
      exact (v.p.r.last (j+1) (le_trans (hj.trans_le r.prior) v.inside.le)).trans
        (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h.high q.setup.beta.le] : -2*β*v.p.N ≤ -(β/2*i.length)+ -(β/2*i.length)))
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact hπ
  have hw : Real.exp (r.logRadius (j+1)) = crossRadius v.p.r j := by
    rw [Visit.Retained.logRadius,if_pos (show j+1 ≤ r.k from hj),
      Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))]
  refine hb.column hmv d₀ (lt_of_le_of_lt hj' v.inside) h₁ (Real.exp_pos _).le ?_ hw
    (r.observable h hj (r.outgoing hj)) (r.observable h hj.le (r.incoming hj))
    (r.experiment h hj (r.outgoing hj)) (r.experiment h hj.le (r.incoming hj))
  intro k
  rw [← neg_mul]
  exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (v.prior_cost h.regular j hj' k)).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

theorem column_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained),
      v.p.Origin W φ L B → n = v.p.i.length →
      (∀ j ≤ r.k, ∀ x ∈ Set.Icc (r.logRadius j) (r.logRadius (j+1)), |r.profile j x| ≤ 1) →
      (∑ l ∈ Finset.range r.k, r.pairCorrection l) ≤ 1/n^3 ∧
      (∑ l ∈ Finset.range r.k, r.cubicCorrection l) ≤ 1/n^3 := by
  obtain ⟨d⟩ := calibration q.setup (m.separation φ L B)
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta)))
  filter_upwards [column_schedule d.lower d.bound d.positive d.rate d.scaled W φ m L B,
    ht.eventually (eventually_ge_atTop (2*Real.pi))] with n he hπ
  intro scope v r h h₀
  subst n
  exact he r h rfl (r.mixed_steps h hmv d hπ)

end Visit.Retained
end Critical.Shield.Alarm
