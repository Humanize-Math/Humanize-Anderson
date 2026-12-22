import Critical.AlarmFluxMixFlow
import Critical.AlarmTransportScale

/-! Smoothing the two relative endpoints commutes with the mixed
flow, its time derivative, and jumps at a fixed insertion time. -/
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


theorem moving_spread {y : ℝ} (h : x < y) (a : RealAxis.HeatSymbol) (t : ℝ) :
    spread h (moving a t x) = moving a t y := by
  have he : spread h (Mass.green a (radiusTime t) (Mass.diagonal x)) =
      Mass.green a (radiusTime t) (spread h (Mass.diagonal x)) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [Mass.spread,torusFourierHeat_repr,green_repr a (Mass.pos _),green_repr a (Mass.pos _),
      torusFourierHeat_repr,mul_left_comm]
  rw [moving,moving,map_add,map_smul,map_smul,he,diagonal_spread]

theorem cov_spread {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator} (hV : SymField V) {y : ℝ} (h : x < y) :
    spread h (covariant μ V x) = covariant μ V y := by
  obtain ⟨_,_,hu⟩ := hV.bound
  simpa only [twoAt,diagonalError,Complex.ofReal_zero,zero_smul,sub_zero] using
    two_spread μ hV.meas hu h 0

theorem mixed_spread (ho : v.p.Origin W φ L B) (hj : j ≤ v.j)
    {t : ℝ} (ht : t ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)))
    {y : ℝ} (h : x < y) :
    spread h (mixedAt v x j t) = mixedAt v y j t := by
  obtain ⟨p,u⟩ := sym_fields (full v) ho hj ht
  simp only [mixedAt,crossAt,crossColumn,map_sub,map_smul,cov_spread _ (p.add u) h,
    cov_spread _ p h,cov_spread _ u h,moving_spread h]

theorem source_spread (ho : v.p.Origin W φ L B) (hj : j ≤ v.j)
    {t : ℝ} (ht : t ∈ Ioo ((full v).logRadius j) ((full v).logRadius (j+1)))
    {y : ℝ} (h : x < y) :
    spread h (mixedSource v x j t) = mixedSource v y j t := by
  have hx := (mixed_flow ho hj x).2 t ht
  have hy := (mixed_flow ho hj y).2 t ht
  have he : ∀ᶠ u in 𝓝 t, u ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) :=
    Icc_mem_nhds ht.1 ht.2
  let T := (spread h).restrictScalars ℝ
  exact (T.hasFDerivAt.comp_hasDerivAt t hx).unique (hy.congr_of_eventuallyEq
    (he.mono fun _ hz => mixed_spread ho hj hz h))

def mixedChange (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) :=
  let t := (full v).logRadius
  Mass.jumpCost t (mixedAt v (t (j+1))) j / radiusTime (t (j+1))

theorem mixed_jump_cost (ho : v.p.Origin W φ L B) (hj : j < v.j)
    {y : ℝ} (hy : (full v).logRadius (j+1) ≤ y) :
    Mass.jumpCost (full v).logRadius (mixedAt v y) j ≤ radiusTime y * mixedChange v j := by
  let x := (full v).logRadius (j+1)
  have hc := spread_l1 (F := fun u => mixedAt v u (j+1) x - mixedAt v u j x) hy
    (fun hw => by rw [map_sub,mixed_spread ho hj ((full v).outgoing hj) hw,
      mixed_spread ho hj.le ((full v).incoming hj) hw])
  refine hc.trans ?_
  have ht : radiusTime x ≤ radiusTime y :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hy) _
  dsimp only [mixedChange]
  rw [← mul_div_assoc,le_div_iff₀ (Mass.pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right ht (volumeCost_pos _)

end Critical.Shield.Alarm.OffBall.Source.Mark

