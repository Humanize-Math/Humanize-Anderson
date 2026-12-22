import PaperAlignment.BlockCells
import PaperAlignment.BlockSpill
import Critical.SpatialChecked
import Critical.JointRates

/-! The enlarged silence event is derived from the actual activation
probabilities. No independence between different cells is used. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

local notation "ν" => (volume : Measure UnitTorus)
variable {β : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath ShortTest ShortTest.ShortAt

theorem wide_clear_event (ha : a.Origin W₀ φ L B)
    (ht : Method.priorSafe a P a.r.k) (hN : 1 ≤ a.N)
    (hc : PaperBlock.SilentCost q.setup a.N) :
    ∃ E : Set (Space Ω), MeasurableSet E ∧
      (Method.supply P).real E ≤ Real.exp (-(β/2)*a.N) ∧ ∀ z ∉ E, WideClear a z := by
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hp,hm,hx,rfl⟩ := ha
  let d := sample φ (Seed.copy W₀ 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let p := (m.rule W₀ r a ⌊i.length⌋₊).paint r hn d
  let f := (m.rule W₀ r a ⌊i.length⌋₊).flow r hn d
  let μ := (law P : Measure (Space Ω))
  change 1 ≤ N at hN
  refine ⟨PaperBlock.wideSpill μ r p,PaperBlock.wideSpill_meas p,?_,?_⟩
  · refine PaperBlock.wideSpill_rare p hc ?_
    intro j hj l
    exact ((measureReal_mono (μ:=μ) (m.alarms W₀ r a hn d j l)).trans
      ((ht j hj).safe l)).trans (Method.deviation_small r j hj start.hl start.hb
        start.high start.offset hx)
  · intro z hz j hj u hu
    change ( (f.layer d (j+1)).start.V z - (f.layer d j).start.V z ) u = 0
    rw [Flow.next,CutLayer.sample,add_sub_cancel_left]
    let t := Real.sqrt (r.t (j+1))
    have hr : 0 ≤ t := Real.sqrt_nonneg _
    have ht' : t ≤ (N^2)^4*t :=
      le_mul_of_one_le_left hr (one_le_pow₀ (one_le_pow₀ hN))
    have hs : ∀ x ∉ outerBall (N^2) t, ∀ v ∈ Metric.closedBall (0:UnitTorus)
        (24*(N^2)^4*t), t/10 ≤ dist x v := by
      intro x hx' v hv
      have hh : 48*((N^2)^4*t) < dist x 0 := lt_of_not_ge hx'
      have hm' := Metric.mem_closedBall.mp hv
      linarith only [hh,hm',ht',hr,dist_triangle x v 0]
    let R := f.layer d j
    have hu' : Screen.Truncated (R.full z) ⌊i.length⌋₊ :=
      ⟨rfl,_,R.measurable,R.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
    have hV := PaperBlock.wide_silent p d hn hz (i:=j) hj (R.Φ u)
      (((hu'.spread measurableSet_closedBall measurableSet_closedBall hs).vanish u hu))
    change R.K (fun _ => true) z (R.Φ u) = 0 at hV
    change R.U (fun _ => true) z u = 0
    rw [CutLayer.U,Screen.correction,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hV,map_zero,smul_zero]

end Critical.Shield.Spatial
