import Critical.AlarmFluxMixFee
import Critical.AlarmFluxMixStep
import Critical.AlarmFluxMixInitial

/-! The mixed jump has exponentially small price. All concentration
inputs here concern the strictly earlier sites of the same mesh. -/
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


local notation "μ" => supply P
local notation "τ" => Scan.Track.logRadius (full v)

theorem jump_aggregate {M n H T D : ℝ} (h : SmallFee M n H)
    (t : SmallFee M n T) (d : SmallFee M n D) (A : ℝ) (ha : 0 ≤ A)
    {k : ℕ} (hk : (k:ℝ) ≤ M*n) {f : ℕ → ℝ} (hf : ∀ j < k, f j ≤ H+4*(T*A+D)) :
    (∑ j ∈ Finset.range k, f j) ≤ (5+4*A)/n^3 := by
  refine (Finset.sum_le_sum (fun j hj => hf j (Finset.mem_range.mp hj))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hh := h k hk
  have ht := mul_le_mul_of_nonneg_right (t k hk) ha
  have hd := d k hk
  simp only [div_eq_mul_inv] at hh ht hd ⊢
  linarith only [hh,ht,hd]

theorem jump_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∀ᶠ n : ℝ in atTop,
    ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → n = v.p.i.length → ∀ {G : ℝ}, r.Anchored G → G ≤ 1 →
      (∑ l ∈ Finset.range r.k, mixedChange v l) ≤ (5+4*(2/(10*q.setup.δ))^2)/n^3 := by
  obtain ⟨a⟩ := pair_window W φ m h hmv L B
  obtain ⟨b⟩ := calibration q.setup (m.separation φ L B)
  obtain ⟨C,d,N,hC,hd,hz⟩ := jump_mark_window W φ m h hmv L B
  obtain ⟨A,R,c,hA,hc,hjump⟩ := jump_exponential q
  let γ := min (β/2) d
  let α := min a.rate γ
  have hγ : 0 < γ := lt_min (half_pos q.beta) hd
  have hα : 0 < α := lt_min a.pos hγ
  have hp := q.setup.loss.pos.le
  let M := q.setup.loss.K
  have hαγ : α*1 ≤ γ := by rw [mul_one]; exact min_le_right _ _
  obtain ⟨U,hu⟩ := column_fee a.low a.bound zero_lt_one hα hαγ hp (b.K+C)
  obtain ⟨T,ht⟩ := column_fee b.lower b.bound b.positive b.rate b.scaled hp b.K
  have he := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta)))
  filter_upwards [hu,ht,scalar_fee (M := M) hc hA,he.eventually (eventually_ge_atTop (2*Real.pi)),
    eventually_ge_atTop a.N,eventually_ge_atTop N,eventually_ge_atTop R,
    eventually_ge_atTop (128*Real.pi),eventually_ge_atTop (12*(1+m.separation φ L B)),
    eventually_ge_atTop (1:ℝ)] with n hu' ht' hv hπ han hn hr h₁ h₂ h₃
  intro s v r ho hlen G hg hg'
  subst n
  let n := v.p.i.length
  have hk : (r.k:ℝ) ≤ M*n := (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
    (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low hp))
  have hs := r.mixed_steps ho hmv b hπ
  have hb := zero_le_one.trans b.lower
  refine jump_aggregate hu'.1 ht'.1 hv _ (by positivity) hk ?_
  intro j hj
  let x := (full v).logRadius (j+1)
  have hj' : j < v.j := hj.trans_le r.prior
  have hst := hs j hj
  rw [tick_same r hj,earlier_field r hj,earlier_field r hj.le] at hst
  have hin := (full v).incoming hj'
  have hout := (full v).outgoing hj'
  have hm := hjump (full v) ho hmv hr hj'
  have hh : |r.profile j x| ≤ 1 := by
    have hh := anchored_variance r ho hg hg' hj.le (r.incoming hj)
    rw [tick_same r hj] at hh
    exact hh.trans (one_div_le_one_div_of_le zero_lt_one
      (Real.one_le_sqrt.mpr h₃) |>.trans_eq (one_div_one))
  have hf := (sym_fields (full v) ho hj' hout).1
  have hb' := (sym_fields (full v) ho hj'.le hin).1
  have ht₀ := ht'.2 (by positivity : 0 ≤ b.K*Real.exp (-(β/2*n))) le_rfl hst hf.observed hb'.observed
  refine jump_price r ho hj rfl ?_ hh ?_ hm
  · intro s hs
    have hg₀ := paired_step a ho hj' han h₁ h₂ (min_le_left _ _ : α ≤ a.rate)
      hst (hz ho hn hj') hs
    have ht₁ : b.K * Real.exp (-(β/2*n)) + C * Real.exp (-(d*n)) ≤
        (b.K+C)*Real.exp (-(γ*n)) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) v.p.i.length_pos.le))) hb)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) v.p.i.length_pos.le))) hC)
    refine hu'.2 (by positivity) ht₁ ?_ (twist_stationary ho hmv hj' hout s).1
      (twist_stationary ho hmv hj'.le hin s).1
    simpa only [one_mul] using hg₀
  · unfold Visit.Retained.profile
    rw [earlier_field r hj,earlier_field r hj.le]
    exact (scalar_change hf.observed hb'.observed).trans ht₀

end Critical.Shield.Alarm.OffBall.Source.Mark

