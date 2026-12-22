import Critical.AlarmRawDense

/-! Identification of the bounded-mesh field follows just from its
countably many Gaussian projections. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω} {J : ℕ}

theorem few_steps (h : b.p.Origin W φ L B) (hj : b.j ≤ J) :
    b.time ≤ (1+q.setup.g)^(J+1) * micro L B b.p.i := by
  have hg := q.setup.ratio
  have ht (i : ℕ) (hi : i ≤ b.p.r.k) :
      b.p.r.t i ≤ (1+q.setup.g)^i*b.p.r.t 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine (b.p.r.step i hi).2.trans ?_
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) (by positivity)
  rw [← h.at_start]
  exact (ht (b.j+1) b.inside).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hj)) (b.p.r.pos _).le)

def price (q : Plan β) (J : ℕ) := (1+q.setup.g)^(J+1)*q.setup.potential

theorem initial_bound (h : b.p.Origin W φ L B) (hj : b.j ≤ J) (ω : Space Ω) :
    b.time*‖(b.p.pre 0).V ω‖ ≤ price q J := by
  have hp := micro_pos h.start.hl h.start.hb b.p.i
  refine (mul_le_mul (few_steps h hj) (h.bounded 0 (Nat.zero_le _) ω) (norm_nonneg _)
    (((b.p.r.pos _).le).trans (few_steps h hj))).trans_eq ?_
  rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
  rfl

def List.X (a : List) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Visit (law P : Measure (Space Ω)) scope)
    (n : ℕ) (ω : Space Ω) (j : ℕ) :=
  raw φ (Seed.copy W 0) (v n).p.i (((v n).site.window ω).testC (a.pair j)) ω

structure Profile (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ)
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (z : ℕ → Space Ω)
    (h : EuclideanRealL2) (J : ℕ) where
  probes : List
  mass : ℕ → ℝ
  regular : ∀ n, (v n).p.Born W φ L B (mass n)
  bounded : ∀ᶠ n in atTop, (v n).j ≤ J
  negligible : Tendsto (fun n => (v n).time*(mass n-1)) atTop (𝓝 0)
  clean : ∀ᶠ n in atTop, z n ∉ changed φ (Seed.copy W 0) B (v n).p.i
  period : Tendsto (fun n => (windows v z n).L) atTop atTop
  limit : ∀ i, Tendsto (fun n => probes.X W φ v n (z n) i) atTop (𝓝 ⟪probes.test i,h⟫_ℝ)

namespace Profile
variable (a : Profile W φ L B v z h J)

include a in
theorem origin (n : ℕ) : (v n).p.Origin W φ L B := (a.regular n).origin

include a in
theorem bounded₀ : ∀ᶠ n in atTop,
    (v n).time*‖((v n).p.pre 0).V (z n)‖ ≤ price q J :=
  a.bounded.mono fun n hn => initial_bound (a.origin n) hn (z n)

theorem entry (i j : ℕ) :
    let k := a.probes.probe i
    let l := a.probes.probe j
    Tendsto (fun n => pair (v n) (z n) k.asLp l.asLp) atTop (𝓝 (charge h k l.asLp)) := by
  intro k l
  have hh := (a.limit (Nat.pair i j)).sub (a.negligible.mul_const ⟪k.asLp,l.asLp⟫_ℝ)
  rw [zero_mul,sub_zero] at hh
  have he : a.probes.pair (Nat.pair i j) = prod k l := by
    simp only [List.pair,Nat.unpair_pair]
    rfl
  rw [charge_prod,← he]
  refine hh.congr' ?_
  filter_upwards [a.clean,eventually_support_subset_rareCenteredOpenCell a.period k,
    eventually_support_subset_rareCenteredOpenCell a.period l] with n hn hk hl
  dsimp only [List.X]
  rw [he,pair_eq (a.regular n) hn k l hk hl]

include a in
theorem field (k : RareWeakPDETest) (y : EuclideanRealL2) :
    Tendsto (fun n => pair (v n) (z n) k.asLp y) atTop (𝓝 (charge h k y)) := by
  refine extend a.probes a.bounded₀ k h (fun i => ?_) y
  let l := a.probes.probe i
  have he := extend a.probes a.bounded₀ l h (fun j => a.entry i j) k.asLp
  have hs : prod k l = prod l k := by
    unfold prod
    congr 1
    exact mul_comm _ _
  rw [charge_prod,hs,← charge_prod]
  exact he.congr' (.of_forall fun _ => pair_swap _ _)

end Profile
end Direct
end Critical.Shield.Alarm
