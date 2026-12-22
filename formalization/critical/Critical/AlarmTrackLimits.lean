import Critical.AlarmCorrectionTests

/-! Initial samples can be tested directly, with no distorted test
vector. At later cuts the finite identity in the earlier medium
yields the same formula with the distorted test and potential. -/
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

namespace Track
variable {v₀ : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}
    (x : Track v₀ ω) (d j : ℕ) (f : EuclideanRealL2) (raw : Bool)

def adjusted (k : UnitTorusL2) :=
  if raw then k else (x.medium (d+j)).state k

def field (f : EuclideanRealL2) :=
  let p := x.medium (d+j)
  if raw then -p.U (x.u d f) else
    p.effective (Mass.heat v₀.p.a (x.level (d+j)).s (x.u d f))

theorem test (h₀ : v₀.p.Origin W φ L B) (k : UnitTorusL2) :
    let w := v₀.site.window ω
    let r := x.adjusted d j raw k
    v₀.time*(⟪k,v₀.p.a.D (x.u d f)⟫_ℂ).re + v₀.time*(⟪k,x.l d f⟫_ℂ).re =
      (⟪k,w.view.adjoint f⟫_ℂ).re -
        (∑ i ∈ Finset.range j, v₀.time*(⟪r,x.cell d i f⟫_ℂ).re) +
      v₀.time*(⟪k,x.field d j raw f⟫_ℂ).re +
      (⟪r-k,w.view.adjoint f - (v₀.time:ℂ) • x.l d f⟫_ℂ).re := by
  cases raw with
  | false => exact x.equation d h₀ j f k
  | true =>
    have he := x.solve d h₀ j f
    rw [principal h₀] at he
    have hh := congrArg (fun y => (⟪k,y⟫_ℂ).re) he
    simp only [inner_add_right,inner_sum,Complex.add_re,Complex.re_sum,inner_smul_right,
      Complex.re_ofReal_mul] at hh
    have hx := congrArg (v₀.time * ·) hh
    dsimp only at hx
    have hp : 0 < v₀.time := v₀.p.r.pos _
    rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at hx
    simp only [adjusted,field,if_true,sub_self,inner_zero_left,Complex.zero_re,add_zero,
      inner_neg_right,Complex.neg_re,← Finset.mul_sum]
    linarith only [hx]

end Track

namespace Series
variable (x : Series v z)

theorem bound (d : ℕ) (f : EuclideanRealL2) (n : ℕ) :
    ‖((x.track n).u d f:UnitTorusL2)‖ ≤ (10*q.setup.δ)⁻¹*‖f‖ := by
  let a := (x.track n).level d
  exact (a.output.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (a.output_bound (mul_pos (by norm_num) q.setup.pos) ((x.track n).prior d))
    (norm_nonneg _))

theorem current :
    Tendsto (fun n => ((x.track n).level 0).s / (v n).time) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (.of_forall fun n =>
    (div_self (show 0 < (v n).time from (v n).p.r.pos _).ne').symm)

def testing (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (d : ℕ) {α : ℝ} (ha : 0 ≤ α) :
    TestingScale (windows v z) where
  period := hp
  α := α
  nonnegative := ha
  τ i := ((x.track i.2).level (d+i.1)).s
  positive i := ((x.track i.2).level (d+i.1)).stage.pos
  small := by
    refine tendsto_rareIteratedLimit_of_fixed_limits (b := fun j =>
      if d+j = 0 then 1 else x.scale (d+j-1)) ?_ ?_
    · intro j
      dsimp only
      generalize d+j = l
      cases l with
      | zero => exact x.current
      | succ l => exact x.ratio hj l
    · have h : Tendsto (fun j => d+j-1) atTop atTop := by
        refine tendsto_atTop.2 fun n => ?_
        filter_upwards [eventually_ge_atTop (n+1)] with j hj
        omega
      refine (x.small.comp h).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with j hj
      rw [if_neg (show d+j ≠ 0 by omega)]
      rfl

end Series
end Critical.Shield.Alarm

