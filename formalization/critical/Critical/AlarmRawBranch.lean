import Critical.AlarmRawMoving
import Critical.AlarmMaskPaths

/-! No exceptional compactness assumptions are required for visits
a bounded number of steps from the initial field. -/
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
variable {J M : ℝ} {K : ℕ}

structure Start (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ)
    (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (K : ℕ) where
  c : ℕ → ℝ
  regular : ∀ n, (v n).p.Born W φ L B (c n)
  bounded : ∀ n, (v n).j ≤ K
  negligible : Tendsto (fun n => ((v n).p.i.ε)^2*(c n-1)) atTop (𝓝 0)

namespace Start
variable (b : Start W φ L B v K)

include b in
theorem negligible_time : Tendsto (fun n => (v n).time*(b.c n-1)) atTop (𝓝 0) := by
  let G := (1+q.setup.g)^(K+1)
  have hg : 0 < G := pow_pos (add_pos zero_lt_one q.setup.ratio) _
  have hs := b.negligible.norm.const_mul G
  rw [norm_zero,mul_zero] at hs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hs)
  let i := (v n).p.i
  have hp : 0 < (v n).time := (v n).p.r.pos ((v n).j+1)
  have hm : micro L B i ≤ i.ε^2 := by
    have hu := Nat.lt_floor_add_one i.length
    have hl := (b.regular n).origin.start.hl
    have hb := (b.regular n).origin.start.hb
    have hm : Real.exp (-2*i.length) = i.ε^2 := by
      rw [neg_mul,Real.exp_neg,← Seed.inv_sq,one_div,inv_inv]
    unfold micro
    exact (div_le_self (Real.exp_pos _).le (by linarith)).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans_eq hm)
  have ht := (few_steps (b.regular n).origin (b.bounded n)).trans
    (mul_le_mul_of_nonneg_left hm hg.le)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (sq_nonneg _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

def picked (b : Start W φ L B v K) (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (a : List) {ρ : ℕ → ℕ} {bad : ℕ → ℕ → Set (Space Ω)}
    (he : Along a.test (a.X W φ v) bad ρ z h) (hf : Focus hr ρ z) :
    Profile W φ L B (v ∘ ρ) z h K where
  probes := a
  mass := b.c ∘ ρ
  regular n := b.regular (ρ n)
  bounded := .of_forall fun n => b.bounded (ρ n)
  negligible := b.negligible_time.comp he.mono.tendsto_atTop
  clean := hf.clean
  period := by
    have hh := Visit.period (b := v ∘ ρ) (hl.comp he.mono.tendsto_atTop)
      (fun n => (hr (ρ n)).high)
    simpa only [one_div] using hh
  limit := he.limit

include b in
theorem identified (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (hg : Matrices v)
    (a : List) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) :
    ByMasks hr a.test (a.X W φ v) bad J := by
  constructor
  · intro ρ ω h he hf x _ y _ _
    exact (b.picked hr hl a he hf).moved (hg.sub he.mono) (hf.sparse hl he.mono) x 0 y
  · intro ρ ω h he hf x _ e _
    refine ⟨(b.picked hr hl a he hf).moved (hg.sub he.mono) (hf.sparse hl he.mono) x 0 _,?_⟩
    intro ht
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop K)).exists
    exact (not_lt.mpr (b.bounded (ρ n)) hn).elim

end Start
end Direct
end Critical.Shield.Alarm
