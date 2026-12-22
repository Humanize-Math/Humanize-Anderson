import Critical.AlarmFluxMixDerivative
import Critical.AlarmFluxRetained

/-! The exact mixed marginal and its source along the physical
ordinary and marked flows. Width y is fixed during differentiation. -/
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

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

def ofBound {Z : Type} [MeasurableSpace Z] {s t C : ℝ} (V : ℝ → Z → UnitTorusOperator)
    (hC : 0 ≤ C) (hb : ∀ x ∈ Icc s t, ∀ z, ‖V x z‖ ≤ C)
    (hm : ∀ x ∈ Icc s t, Measurable (fun z => V x z unitVector))
    (hf : ∀ z, ContinuousOn (fun x => V x z) (Icc s t)) :
    Column s t V :=
  columnOf V {
    bound := C
    nonneg := hC
    size := by
      intro x hx z
      refine ((V x z).le_opNorm _).trans ?_
      rw [show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,mul_one]
      exact hb x hx z
    meas := hm
    cont := fun z => (ContinuousLinearMap.apply ℂ UnitTorusL2 unitVector).continuous.comp_continuousOn
      (hf z) }

theorem fieldFlow (r : Scan.Track v) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k) :
    Nonempty (ColumnFlow (r.logRadius j) (r.logRadius (j+1)) (r.field j) (r.velocity j)) ∧
    Nonempty (ColumnFlow (r.logRadius j) (r.logRadius (j+1)) (J r j) (velocity r j)) := by
  obtain ⟨C,hC,hb⟩ := r.bounded ho hj
  obtain ⟨D,hD,hd⟩ := bounded r ho hj
  have hf (z) : ContinuousOn (fun s => r.field j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    fun s hs => (r.flow ho hj hs z).continuousWithinAt
  have hg (z) : ContinuousOn (fun s => r.velocity j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    ((hf z).mul (continuous_connector _).continuousOn).mul (hf z)
  have hm (z) : ContinuousOn (fun s => J r j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    Flux.continuous ho (hj.trans r.prior) z true
  have hv (z) : ContinuousOn (fun s => velocity r j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    (((hm z).mul (continuous_connector _).continuousOn).mul (hf z)).add
      (((hf z).mul (continuous_connector _).continuousOn).mul (hm z))
  refine ⟨⟨⟨ofBound _ hC (fun _ hx z => (hb _ hx z).1)
    (fun _ hx => r.measurable_field ho.regular hj hx _) hf,
    ofBound _ hC (fun _ hx z => (hb _ hx z).2)
      (fun _ hx => r.measurable_velocity ho.regular hj hx _) hg,?_⟩⟩,
    ⟨⟨ofBound _ hD (fun _ hx z => (hd _ hx z).1)
      (fun _ hx => J_meas r ho hj hx _) hm,
    ofBound _ hD (fun _ hx z => (hd _ hx z).2)
      (fun _ hx => velocity_meas r ho hj hx _) hv,?_⟩⟩⟩
  · intro x hx z
    exact (r.flow ho hj (Ioo_subset_Icc_self hx) z).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  intro x hx z
  have hh := Ioo_subset_Icc_self hx
  rw [← velocity_eq r ho hj hh z]
  exact Flux.derivative ho (hj.trans r.prior) hh z true

def mixedAt (v : Visit (law P : Measure (Space Ω)) scope) (y : ℝ) (j : ℕ) (x : ℝ) :=
  crossAt (supply P) ((full v).field j x) (J (full v) j x) v.p.a x y

def mixedSource (v : Visit (law P : Measure (Space Ω)) scope) (y : ℝ) (j : ℕ) (x : ℝ) :=
  crossSource (supply P) ((full v).field j x) (J (full v) j x)
    ((full v).velocity j x) (velocity (full v) j x) v.p.a x y

theorem mixed_flow (ho : v.p.Origin W φ L B) (hj : j ≤ v.j) (y : ℝ) :
    ContinuousOn (mixedAt v y j) (Icc ((full v).logRadius j) ((full v).logRadius (j+1))) ∧
    ∀ x ∈ Ioo ((full v).logRadius j) ((full v).logRadius (j+1)),
      HasDerivAt (mixedAt v y j) (mixedSource v y j x) x := by
  obtain ⟨⟨p⟩,⟨u⟩⟩ := fieldFlow (full v) ho hj
  exact cross_flow (supply P) p u v.p.a y

theorem mixed_self (r : v.Retained) (hj : j ≤ r.k) (x : ℝ) :
    mixedAt v x j x = mixedError v j x (r.profile j x) := by
  unfold Visit.Retained.profile
  rw [earlier_field r hj]
  rfl

end Critical.Shield.Alarm.OffBall.Source.Mark

