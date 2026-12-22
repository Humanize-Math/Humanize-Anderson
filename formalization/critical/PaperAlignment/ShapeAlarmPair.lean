import PaperAlignment.ShapeAlarmBundle
import PaperAlignment.ShapeAlarmCharges

/-! Simultaneous paired tapes and their seed and jump estimates. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixWindowN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


structure SegmentPairWindow
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) where
  K : ℝ
  E : ℝ
  rate : ℝ
  N : ℝ
  low : 1 ≤ K
  bound : 0 ≤ E
  pos : 0 < rate
  mix : ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
    v.p.Origin W (segment φ ψ tₛ htₛ) L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
    ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
    ∀ {D α : ℝ}, 128*Real.pi ≤ D → α ≤ rate →
    Real.exp x + m.padding (segment φ ψ tₛ htₛ) v.p.i v.p.r j ≤ D*Real.exp x/12 →
    ∀ {c : ℝ}, |c| ≤ 1 →
    ColumnMix (supply P) (evaluation (supply P) (pairedField v j x c) x)
      (K/Real.exp x^2) (E/Real.exp x^2) D α (Real.exp x)

def SegmentPairWindow.atShape {φ ψ : UnitTorusMollifier} (a : SegmentPairWindow W φ ψ m L B)
    {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1) : PairWindow W (segment φ ψ tₛ htₛ) m L B :=
  ⟨a.K,a.E,a.rate,a.N,a.low,a.bound,a.pos,a.mix htₛ⟩

theorem segment_pair_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) : Nonempty (SegmentPairWindow W φ ψ m L B) := by
  obtain ⟨H,b,N,hH,hb,hp⟩ := segment_paired_tape W φ ψ m h L B
  obtain ⟨C,d⟩ := spatial_cost (half_pos hb)
  have hc := d.bound
  refine ⟨⟨max 1 (2*H*C),2*H*C,b/(256*Real.pi),N,le_max_left _ _,by positivity,by positivity,?_⟩⟩
  intro tₛ htₛ s v ho hn j hj x hx D α hd ha hpad c hc
  obtain ⟨hh,hz,hr⟩ := twist_stationary ho hmv hj hx c
  exact read_column_tape (v := v) hh hz hr hd hH (le_max_right _ _) d ha
    (hj.trans_lt v.inside) hpad (hp htₛ ho hn hj hx hc)

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixSeedN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem segment_seed_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ tₛ htₛ) L B → ∀ {c : ℝ}, v.p.Born W (segment φ ψ tₛ htₛ) L B c → n = v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt n ≤ A →
      ∀ {G : ℝ}, r.Anchored G → G ≤ 1 →
      let x := (full v).logRadius 0
      volumeCost (mixedAt v x 0 x) ≤ radiusTime x * (C/fourthRoot n) := by
  obtain ⟨a⟩ := segment_pair_window W φ ψ m h hmv L B
  obtain ⟨C,d⟩ := spatial_cost (show 0 < a.rate/8 by have := a.pos; positivity)
  obtain ⟨M,K,E,b,hM,_,_,_,hs⟩ := Visit.Retained.segment_start_column_window W φ ψ m L B A hmv
  have hc := d.bound
  have he := a.bound
  have hm := nearSeed_nonneg hM
  let R := C*(8*a.K^2*(2*nearSeed M+a.E))
  let J := (2/(10*q.setup.δ))^2
  have ht := startGap_top a.pos
  refine ⟨R/2+4*J,by unfold R J; positivity,?_⟩
  filter_upwards [hs,ht.eventually (eventually_ge_atTop (128*Real.pi)),
    ht.eventually (eventually_ge_atTop (12*(1+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B))),
    eventually_ge_atTop a.N,eventually_ge_atTop (1:ℝ)] with n h₀ h₁ h₂ hn hu
  intro tₛ htₛ s v r ho c hb hlen hi ha G hg hg' x
  subst n
  have h₃ := seed_polarized r ho (a.atShape htₛ) d hn (h₀ htₛ r ho hb rfl hi ha) h₁ h₂
  have h₄ : |r.profile 0 x| ≤ 1/fourthRoot v.p.i.length := by
    have hh := anchored_variance r ho hg hg' (Nat.zero_le _) r.start_left
    rw [tick_same r (Nat.zero_le _),← fourthRoot_two v.p.i.length_pos] at hh
    exact hh.trans (one_div_le_one_div_of_le (Real.exp_pos _)
      (le_self_pow₀ (fourthRoot_ge hu) (by decide)))
  dsimp only [SegmentPairWindow.atShape] at h₃
  exact (seed_price r ho rfl h₃ h₄).trans_eq (by unfold R J x; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixJumpsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


local notation "μ" => supply P

theorem segment_jump_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∀ᶠ n : ℝ in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ tₛ htₛ) L B → n = v.p.i.length → ∀ {G : ℝ}, r.Anchored G → G ≤ 1 →
      (∑ l ∈ Finset.range r.k, mixedChange v l) ≤ (5+4*(2/(10*q.setup.δ))^2)/n^3 := by
  obtain ⟨a⟩ := segment_pair_window W φ ψ m h hmv L B
  obtain ⟨b⟩ := calibration q.setup (m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B)
  obtain ⟨C,d,N,hC,hd,hz⟩ := segment_jump_mark_window W φ ψ m h hmv L B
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
    eventually_ge_atTop (128*Real.pi),eventually_ge_atTop (12*(1+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B)),
    eventually_ge_atTop (1:ℝ)] with n hu' ht' hv hπ han hn hr h₁ h₂ h₃
  intro tₛ htₛ s v r ho hlen G hg hg'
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
    have hg₀ := paired_step (a.atShape htₛ) ho hj' han h₁ h₂ (min_le_left _ _ : α ≤ a.rate)
      hst (hz htₛ ho hn hj') hs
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
end
