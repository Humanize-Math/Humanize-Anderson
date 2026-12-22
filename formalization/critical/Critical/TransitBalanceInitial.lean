import Critical.TransitBalanceClock

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}



private theorem size_now {H : ℝ} (e : WideRecord W φ m L B H v.p) (hn : 1 ≤ v.p.i.length) :
    ∃ c, v.p.Born W φ (L+1) B c ∧ v.p.i.strength ≤ 2*Real.pi ∧
      |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ |H| *(2*Real.pi)^2 := by
  obtain ⟨c,hc,h⟩ := e.born
  let i := v.p.i
  have hs := e.corridor.strength
  refine ⟨c,hc,hs,?_⟩
  have ht : 1 ≤ Real.sqrt i.length := Real.one_le_sqrt.mpr hn
  have ht' := zero_lt_one.trans_le ht
  have h₁ : |c-1| * i.ε^2 ≤ |H| *(i.strength/Real.sqrt i.length)^2 :=
    ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp h).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h₁ ht'.le).trans ?_
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_comm (i.strength^2),sq (Real.sqrt i.length),
    mul_div_mul_left _ _ ht'.ne']
  exact mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg _) ht).trans
    (pow_le_pow_left₀ i.coupling_pos.le hs 2)) (abs_nonneg _)

theorem initial_fee (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L H : ℝ) (hb : 0 < B)
    (h : m.Profiles) (hmv : MovingProbes m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
    ∀ {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope),
      WideRecord W φ m L B H v.p → v.p.i.length = n → |initialJ v - 1| ≤ D*billJ n := by
  have hA : 0 ≤ |H| *(2*Real.pi)^2 := by positivity
  obtain ⟨_,_,N₁,_,_,htape⟩ := Mark.defect_tape (L := L+1) (B := B) W φ m h
  obtain ⟨D,N₂,hD,hM⟩ := Mark.defect_moments (L := L+1) W φ m hA hb
  obtain ⟨C,hC,hc⟩ := mode_error
  refine ⟨C*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₁,eventually_ge_atTop N₂,eventually_ge_atTop (1:ℝ)]
    with n hn₁ hn₂ hn
  intro scope v e heq
  subst n
  obtain ⟨c,ho,hs,hm⟩ := size_now (v := v) e hn
  obtain ⟨F,hF,_,he⟩ := htape ho.origin hn₁
  have hvar := hM ho hn₂ hs hm F hF he
  let x := Boot.start v
  let V := fun z => J (full v) 0 x z - 1
  have he' : (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z)) =
      F ∘ m.data W φ v.p.i v.p.r 0 := he
  have hh₀ : Moments (supply P) id (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z))
      (Real.exp x) v.p.i.length D (1/Real.sqrt v.p.i.length) := by
    rw [he']
    exact hvar
  rw [initialJ_shift ho.origin]
  exact hc (Real.exp_pos _) hn hD (by positivity : 0 ≤ 1/Real.sqrt v.p.i.length)
    (Force.eighth x) V
    (subtract_one (controlJ _ ho.origin hmv (Nat.zero_le _) (Boot.start_region v)).1) hh₀


theorem earlier_fee (q : Seed.Plan β) :
    ∃ A d : ℝ, 0 ≤ A ∧ 0 < d ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope),
      v.p.Origin W φ L B → MovingProbes m → v.p.i.length = n →
      jumpCost (full v) ≤ A*n*Real.exp (-(d*n)) := by
  obtain ⟨A,N,d,hA,hd,h⟩ := jump_exponential q
  refine ⟨q.setup.loss.K*A,d,mul_nonneg q.setup.loss.pos.le hA,hd,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro Ω _ P W φ m L B scope v ho hmv heq
  subst n
  let r := full v
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*v.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  refine (Finset.sum_le_sum (s := Finset.range r.k)
    (fun j hj => h r ho hmv hn (Finset.mem_range.mp hj))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (mul_nonneg hA (Real.exp_pos _).le)).trans_eq ?_
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

