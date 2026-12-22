import Critical.AlarmFluxMixCoarse
import Critical.AlarmFluxMixBundle
import Critical.AlarmFluxMixPath

/-! The spatially centered column of the marked patch agrees
pointwise with the integral of the corresponding real heat kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance mixBaselineInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}


theorem centered_residual {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {T : Z → UnitTorusOperator} (h : SymField T) (x : ℝ) (z : Z) :
    centeredColumn ν (markResidual ν T x) z = markResidual ν T x z unitVector := by
  let c := ∫ z, Kernel.constant T z ∂ν
  let R := fun z => T z - (c:ℂ) • (1:UnitTorusOperator)
  change centeredColumn ν ((radiusTime x)⁻¹ • R) z = ((radiusTime x)⁻¹ • R z) unitVector
  rw [center_scale,ContinuousLinearMap.smul_apply]
  unfold R
  rw [erase_center ν h,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply]
  rfl

theorem coarse_discrepancy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∃ C N : ℝ, 0 ≤ C ∧
      ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W φ L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
      ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      ∀ {y : ℝ}, Real.exp x ≤ Real.exp y / 2 → Real.exp y ≤ 1/2 → ∀ p l,
        discrepancy (full v) y p l j x ≤ C*(Real.exp x/Real.exp y) := by
  obtain ⟨H,b,D,γ,N,hH,hb,hD,hγ,hbase⟩ := bundle_bound W φ m h hmv L B
  obtain ⟨M,hd⟩ := spatial_cost (half_pos hb)
  let α := b/(256*Real.pi)
  let R := max (128*Real.pi) (12*(1+m.separation φ L B))
  have hr : 0 ≤ R := by unfold R; positivity
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨C,hC,hc⟩ := mix_heat_coarse hb hH (show 0 ≤ 2*H*M by have := hd.bound; positivity) hr hα
  refine ⟨C,N,hC,?_⟩
  intro s v ho hn j hj x hx y hxy hy p l
  let T := patchField v j x
  have d := (hbase ho hn hj hx).1.mark
  have ht := (sym_fields (full v) ho hj hx).2
  have hg : ∀ z a, readRow a (raw (Force.eighth x) (T z)) = evaluation μ T x z a := by
    intro z a
    rw [readRow_raw _ _ _ (d.real z),evaluation]
    unfold T patchField
    rw [centered_residual _ ht]
    rfl
  have hF (z a u) : |raw (Force.eighth x) (T z) (a,u)| ≤
      H*(Real.exp x)⁻¹^6*edge b (Real.exp x) a u := by
    obtain ⟨F,_,hF,he⟩ := d.localize
    change |(raw (Force.eighth x) ∘ patchField v j x) z (a,u)| ≤ _
    rw [he]
    exact hF.edges _ a u
  have hR : InRange μ T x (2*H*M) (2*H*M) R α :=
    d.read ho hj hx hH (le_max_left _ _) (le_max_right _ _) hd
  refine le_trans (le_of_eq ?_) (hc hxy hy hF hg (d.field.observed.eval_meas μ x) hR p l)
  unfold discrepancy
  apply integral_congr_ae
  filter_upwards with z
  let c := meanJ (full v) j x
  change _ = |heatPoint y p l (radiusTime x • ((radiusTime x)⁻¹ •
    (J (full v) j x z - (c:ℂ) • (1:UnitTorusOperator))))|
  rw [smul_inv_smul₀ (Mass.pos x).ne',Complex.coe_smul,map_sub,map_smul,smul_eq_mul]

end Critical.Shield.Alarm.OffBall.Source.Mark

