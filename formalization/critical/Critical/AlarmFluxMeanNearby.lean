import Critical.AlarmFluxMeanFlow
import Critical.AlarmFluxMomentMean
import Critical.AlarmFluxProfile

/-! Local jumps of the marked spatial mean are small because only
the earlier, exponentially rare activations are involved. -/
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

def billJ (n : ℝ) := amount n (1/Real.sqrt n) 1

theorem billJ_nonneg {n : ℝ} (hn : 1 ≤ n) : 0 ≤ billJ n :=
  Mark.bound hn (by positivity) _

theorem billJ_small : Tendsto billJ atTop (𝓝 0) := by
  have hh := (tendsto_roughThreshold_atTop_zero 1 8).add
    (tendsto_roughThreshold_atTop_zero 1 0)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  simp only [roughThreshold,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hn.le,
    billJ,amount,Increment.small,one_div,one_mul,pow_zero,mul_one,
    Nat.cast_one,Real.sqrt_one]
  rw [Real.sqrt_eq_rpow,one_div]

theorem jump_slow (q : Seed.Plan β) :
    ∃ C N : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Scan.Track v), v.p.Origin W φ L B → MovingProbes m → N ≤ v.p.i.length →
    ∀ {j}, j < r.k →
    let x := r.logRadius (j+1)
    |meanJ r (j+1) x - meanJ r j x| ≤ C * billJ v.p.i.length := by
  obtain ⟨A,hA,hM⟩ := Mark.jump_moments q
  obtain ⟨D,hD,hh⟩ := mode_error
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 (hM.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨D*A,max N₂ (2*N₃),by positivity,?_⟩
  intro Ω _ P W φ m L B scope v r ho hmoves hlen j hj x
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hlen
  obtain ⟨hm',hlen'⟩ := hm _ hn₂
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
  have hvar := hm' r ho rfl hj hπ
  rw [he] at hvar
  have hi := hh hw hlen' hA (by positivity : 0 ≤ 1/Real.sqrt v.p.i.length)
    (Force.eighth x) V (jump_control r ho hmoves hj) hvar
  obtain ⟨⟨a⟩,_,_⟩ := mode_moments r ho hj.le
  obtain ⟨⟨b⟩,_,_⟩ := mode_moments r ho hj
  change |(∫ z, Flux.pair unitVector unitVector (J r (j+1) x z) ∂supply P) -
    ∫ z, Flux.pair unitVector unitVector (J r j x z) ∂supply P| ≤ _
  rw [← integral_sub (b.int (r.outgoing hj)) (a.int (r.incoming hj))]
  simp_rw [← map_sub]
  exact hi

theorem previous {D : ℝ} (hd : 0 ≤ D)
    (ha : ∀ j ≤ v.j,
      let r := full v
      |meanJ r j (r.logRadius (j+1)) - meanJ r j (r.logRadius j)| ≤ D)
    (hb : ∀ j < v.j,
      let r := full v
      |meanJ r (j+1) (r.logRadius (j+1)) - meanJ r j (r.logRadius (j+1))| ≤ D)
    (d : ℕ) :
    |zeroMode v d - zeroMode v 0| ≤ d*(D+D) := by
  let r := full v
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (zeroMode v d) _).trans ((add_le_add ?_ ih).trans_eq (add_comm _ _))
    rcases lt_or_ge d v.j with hh|hh
    · let i := v.j-(d+1)
      have hi : i < v.j := by unfold i; omega
      have he : zeroMode v d = meanJ r (i+1) (r.logRadius (i+1+1)) := by
        change meanJ r (v.j-d) (r.logRadius (v.j-d+1)) = _
        rw [show v.j-d = i+1 by unfold i; omega]
      rw [abs_sub_comm,he]
      exact (abs_sub_le _ (meanJ r (i+1) (r.logRadius (i+1))) _).trans
        (add_le_add (ha _ hi) (hb _ hi))
    · have he : zeroMode v (d+1) = zeroMode v d := by
        change meanJ r (v.j-(d+1)) (r.logRadius (v.j-(d+1)+1)) =
          meanJ r (v.j-d) (r.logRadius (v.j-d+1))
        rw [Nat.sub_eq_zero_of_le hh,Nat.sub_eq_zero_of_le (hh.trans (Nat.le_succ d))]
      rw [he,sub_self,abs_zero]
      exact add_nonneg hd hd

end Critical.Shield.Alarm.OffBall.Source.Mark
