import Critical.AlarmFluxMeanTail

/-! All jumps strictly before the stopping site have vanishing total
cost. Their number can be proportional to the logarithmic cutoff. -/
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

theorem jump_exponential (q : Seed.Plan β) :
    ∃ C N d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Scan.Track v), v.p.Origin W φ L B → MovingProbes m → N ≤ v.p.i.length →
    ∀ {j}, j < r.k →
    let x := r.logRadius (j+1)
    |meanJ r (j+1) x - meanJ r j x| ≤ C * Real.exp (-(d*v.p.i.length)) := by
  obtain ⟨A,d,hA,hd,hM⟩ := Mark.jump_first q
  obtain ⟨D,hD,hh⟩ := first_error
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 (hM)
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨D*A,max N₂ (2*N₃),d,by positivity,hd,?_⟩
  intro Ω _ P W φ m L B scope v r ho hmoves hlen j hj x
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hlen
  have hj' := (hj.trans_le r.prior).trans v.inside
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch v.p.r _ hj'
  have hw : 0 < crossRadius v.p.r j := Real.sqrt_pos.mpr (v.p.r.pos _)
  let V := fun z => J r (j+1) x z - J r j x z
  have he : changeAt r j =
      fun z => ((crossRadius v.p.r j)^2)⁻¹ • raw (Force.eighth x) (V z) := by
    funext z
    unfold V
    rw [raw_sub,smul_sub,← Scan.jump_radius r hj]
    rfl
  have hvar := hm _ hn₂ r ho rfl hj hπ
  rw [he] at hvar
  have hi := hh hw (by positivity : 0 ≤ A * Real.exp (-(d*v.p.i.length)))
    (Force.eighth x) V (jump_control r ho hmoves hj) hvar
  obtain ⟨⟨a⟩,_,_⟩ := mode_moments r ho hj.le
  obtain ⟨⟨b⟩,_,_⟩ := mode_moments r ho hj
  change |(∫ z, Flux.pair unitVector unitVector (J r (j+1) x z) ∂supply P) -
    ∫ z, Flux.pair unitVector unitVector (J r j x z) ∂supply P| ≤ _
  rw [← integral_sub (b.int (r.outgoing hj)) (a.int (r.incoming hj))]
  simp_rw [← map_sub]
  rw [mul_assoc]
  exact hi


def jumpCost (r : Scan.Track v) :=
  ∑ j ∈ Finset.range r.k, |meanJ r (j+1) (r.logRadius (j+1)) - meanJ r j (r.logRadius (j+1))|

theorem jump_limit {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    (ho : ∀ n, (v n).p.Origin W φ L B) (hmv : MovingProbes m)
    (hlen : Tendsto (length v) atTop atTop) :
    Tendsto (fun n => jumpCost (full (v n))) atTop (𝓝 0) := by
  obtain ⟨A,N,d,hA,hd,h⟩ := jump_exponential q
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) d hd).comp hlen).const_mul
    (q.setup.loss.K*A)
  rw [mul_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N] with n hn
  let r := full (v n)
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*length v n :=
    (Nat.cast_le.mpr (r.prior.trans (v n).inside.le)).trans
      ((v n).p.r.count.trans (mul_le_mul_of_nonneg_left (ho n).start.low q.setup.loss.pos.le))
  refine (Finset.sum_le_sum (s := Finset.range r.k)
    (fun j hj => h r (ho n) hmv hn (Finset.mem_range.mp hj))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (mul_nonneg hA (Real.exp_pos _).le)).trans_eq ?_
  dsimp only [Function.comp_apply,length]
  rw [Real.rpow_one,neg_mul]
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark
