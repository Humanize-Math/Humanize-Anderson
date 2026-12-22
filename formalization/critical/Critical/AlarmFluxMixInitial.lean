import Critical.AlarmFluxMixWindow
import Critical.AlarmFluxMixBudget
import Critical.AlarmColumnFilter

/-! Initial mixed covariance. The two signs differ only in the
ordinary column, whose microscopic fourth moment is small. -/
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


def startGap (a n : ℝ) := (1/(2*a))*Real.log n

theorem startGap_top {a : ℝ} (ha : 0 < a) : Tendsto (startGap a) atTop atTop :=
  Real.tendsto_log_atTop.const_mul_atTop (by positivity : 0 < 1/(2*a))

theorem startGap_cost {a n : ℝ} (ha : 0 < a) (hn : 0 < n) (K E M : ℝ) :
    columnCost K a (startGap a n) (2*nearSeed M/Real.sqrt n) E =
      8*K^2*(2*nearSeed M+E)/fourthRoot n := by
  have he : a*startGap a n/2 = Real.log n/4 := by unfold startGap; field_simp; ring
  rw [columnCost,he,Real.exp_neg,← fourthRoot_two hn]
  have hp : 0 < fourthRoot n := Real.exp_pos _
  change 8*K^2*(2*nearSeed M/fourthRoot n^2 * fourthRoot n + E*(fourthRoot n)⁻¹) = _
  field_simp
  ring

theorem anchored_variance (r : v.Retained) (ho : v.p.Origin W φ L B)
    {G : ℝ} (d : r.Anchored G) (hg : G ≤ 1) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    |r.profile j x| ≤ 1/Real.sqrt v.p.i.length := by
  obtain ⟨A,ha⟩ := (r.observable ho hj hx).bound
  rw [abs_of_nonneg (show 0 ≤ r.profile j x from variance_nonneg _ _)]
  exact (profile_bound (supply P) (r.measurable_field ho.regular hj hx _) ha x).trans
    (((d.size j hj x hx).2).trans (div_le_div_of_nonneg_right hg (Real.sqrt_nonneg _)))

theorem seed_polarized (r : v.Retained) (ho : v.p.Origin W φ L B)
    (a : PairWindow W φ m L B) {M K E α C : ℝ} (d : SpatialCost (a.rate/8) C)
    (hn : a.N ≤ v.p.i.length)
    (hs : StartColumn (supply P) (r.field 0 (r.logRadius 0)) (r.logRadius 0) v.p.i.length M K E α)
    (hd : 128*Real.pi ≤ startGap a.rate v.p.i.length)
    (hp : 12*(1+m.separation φ L B) ≤ startGap a.rate v.p.i.length) :
    let x := (full v).logRadius 0
    volumeCost (componentAt v 0 x 1 - componentAt v 0 x (-1)) ≤
      C*(8*a.K^2*(2*nearSeed M+a.E)/fourthRoot v.p.i.length) := by
  intro x
  have hx : x ∈ Icc ((full v).logRadius 0) ((full v).logRadius 1) :=
    left_mem_Icc.mpr ((full v).ordered _ (Nat.zero_le _))
  have hv : Real.exp x = Real.sqrt v.p.τ := by
    have ht : 0 < v.p.τ := v.p.r.start ▸ v.p.r.pos 0
    unfold x
    rw [← tick_same r (Nat.zero_le _),r.log_first,Real.exp_log (Real.sqrt_pos.mpr ht)]
  obtain ⟨_,hb⟩ := ho.born
  have hh : Real.exp x + m.padding φ v.p.i v.p.r 0 ≤
      startGap a.rate v.p.i.length * Real.exp x / 12 := by
    have h₀ := hb.padding (lt_of_le_of_lt (Nat.zero_le _) v.inside) (le_refl (8*m.separation φ L B))
    rw [hv]
    linarith only [h₀,mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg v.p.τ)]
  have he {c : ℝ} (hc : |c| ≤ 1) := a.mix ho hn (Nat.zero_le _) hx hd (le_refl a.rate) hh hc
  obtain ⟨h,g⟩ := sym_fields (full v) ho (Nat.zero_le _) hx
  rw [tick_same r (Nat.zero_le _),earlier_field r (Nat.zero_le _)] at hs
  have ht := v.p.i.length_pos
  have h₁ := initial_difference ht h g hs.fourth
  have hm := nearSeed_nonneg hs.fourth.bound
  have hw := (he (c := 1) (by norm_num)).pair_change (he (c := -1) (by norm_num))
    h₁ (Real.exp_pos _) a.low a.pos (by positivity) a.bound
  rw [← startGap_cost a.pos ht]
  exact (d.pair (F := fun p q =>
    pairValue (supply P) (evaluation (supply P) (pairedField v 0 x 1) x) p q -
    pairValue (supply P) (evaluation (supply P) (pairedField v 0 x (-1)) x) p q)
    ((h.twisted g x 1).observed.pair_diff (supply P) (h.twisted g x (-1)).observed x)
    (columnCost_nonneg (by positivity) a.bound) hw).size

end Critical.Shield.Alarm.OffBall.Source.Mark

