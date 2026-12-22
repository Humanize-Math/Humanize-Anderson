import PaperAlignment.ShapeAlarmCubicDrive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance instShapeAlarmCubicLocalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent
set_option synthInstance.maxHeartbeats 130000
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

namespace ShapeDrive
variable (d : ShapeDrive F r₀ w v l)


open Alarm.OffBall.Collar
theorem change_local (hA : 1 ≤ (⌊A⌋₊:ℝ)) {T : ℝ} {x : UnitTorus}
    {a b : ℕ → Tape j} (h : ∀ n, matchOn j (a n) (b n) x (T + m.cost F.grid ⌊A⌋₊ j))
    {f : H} (hf : Inside f x T) (n : ℕ) :
    d.change j a n f = d.change j b n f := by
  have hh {l : ℕ} {u : Input} {r : Shape} (p : (F.pinned r).Room u) (k : ℕ) (hk : k ≤ j) :
      (p.play j k).V (a l) f = (p.play j k).V (b l) f := by
    refine m.interior_action p.data.i F.grid B p.data.c p.data.kinetic p.symbol
      (s₀).rolling_good.2.1.1 j hA k ?_ f hf
    have hc : m.cost F.grid ⌊A⌋₊ k ≤ m.cost F.grid ⌊A⌋₊ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ =>
        (Real.sqrt_nonneg _).trans (m.reach_large hA (Real.sqrt_pos.mpr (F.grid.pos _))))
    exact (h l).shrink (by rw [dist_self,zero_add];gcongr)
  simp only [change,shifted,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    hh (d.along n) j le_rfl,hh d.home j le_rfl,
    hh (d.along n) 0 (Nat.zero_le _),hh d.home 0 (Nat.zero_le _)]

def derivative (u : ℕ → Tape j) (f : H) :=
  limUnder atTop (fun n => d.change j u n f)

theorem derivative_meas {f : (ℕ → Tape j) → H} (hf : Measurable f) :
    Measurable (fun u => d.derivative u (f u)) := by
  let F (n : ℕ) (u : ℕ → Tape j) := d.change j u n (f u)
  have hc : Continuous (fun p : Op × H => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm (n) : StronglyMeasurable (F n) :=
    hc.comp_stronglyMeasurable ((d.change_meas j n).prodMk hf.stronglyMeasurable)
  exact (StronglyMeasurable.limUnder (l:=atTop) (f:=F) hm).measurable

def localTrace (j : ℕ) (x : UnitTorus) (R : ℝ) :=
  Paths.patch x (12*R) R ∘ d.trace j

theorem localTrace_meas (j : ℕ) (x : UnitTorus) (R : ℝ) :
    Measurable (d.localTrace j x R) :=
  (Paths.patch_meas x (12*R) R).comp (d.trace_meas j)
theorem local_recover (hj : j ≤ F.grid.k)
    (hA : 1 ≤ (⌊A⌋₊:ℝ)) :
    ∀ᵐ z ∂(ν₀).restrict (d.home.safe j), ∀ (x : UnitTorus) (R : ℝ),
      0 < R → m.cost F.grid ⌊A⌋₊ j ≤ R → ∀ f : H, Inside f x (10*R) →
      d.derivative (d.localTrace j x R z) f = d.excess j z f := by
  filter_upwards [d.limit hj] with z hz x R hr hc f hf
  have he (n) : matchOn j (d.trace j z n) (d.localTrace j x R z n) x
      (10*R + m.cost F.grid ⌊A⌋₊ j) := by
    intro l y hy
    exact Alarm.splice_inner hr (d.trace j z n) l y
      (Metric.closedBall_subset_closedBall (by linarith only [hc,hr] :
        10*R + m.cost F.grid ⌊A⌋₊ j ≤ 12*R) hy)
  have h : Continuous (fun L : Op => L f) := continuous_id.clm_apply continuous_const
  have hl : Tendsto (fun n => d.change j (d.localTrace j x R z) n f)
      atTop (𝓝 (d.excess j z f)) :=
    ((h.tendsto _).comp hz).congr (d.change_local hA he hf)
  exact hl.limUnder_eq

def primary (j : ℕ) (z : ℕ → Ω) := d.trace j z 0

def velocity (j : ℕ) (S : Set (ℕ → Ω)) (z : ℕ → Ω) :=
  S.indicator (fun t => limUnder atTop (d.change j (d.trace j t))) z

theorem velocity_meas (j : ℕ) (hE : MeasurableSet E) :
    StronglyMeasurable (d.velocity j E) := by
  let F (n : ℕ) (z : ℕ → Ω) := d.change j (d.trace j z) n
  have hm (n) : StronglyMeasurable (F n) :=
    (d.change_meas j n).comp_measurable (d.trace_meas j)
  exact (StronglyMeasurable.limUnder (l:=atTop) (f:=F) hm).indicator hE

theorem velocity_eq (hj : j ≤ F.grid.k) (hE : MeasurableSet E)
    (he : E ⊆ d.home.safe j) :
    ∀ᵐ z ∂ν₀, d.velocity j E z = E.indicator (d.excess j) z := by
  have hh : ∀ᵐ z ∂(ν₀).restrict E,
      Tendsto (d.change j (d.trace j z)) atTop (𝓝 (d.excess j z)) :=
    ae_mono (Measure.restrict_mono he le_rfl) (d.limit hj)
  filter_upwards [ae_restrict_iff' hE |>.mp hh] with z hz
  by_cases h : z ∈ E
  · rw [velocity,indicator_of_mem h,indicator_of_mem h]
    exact (hz h).limUnder_eq
  · rw [velocity,indicator_of_not_mem h,indicator_of_not_mem h]

theorem measured (a : Contact (Tape j) β) (hE : MeasurableSet E) (f g : H) :
    Measurable (Outer.Residual.entry a (d.primary j) (d.velocity j E) f g) := by
  have hh (f : H) : Measurable (fun z => state a z f) :=
    measurable_const.sub (measurable_operator_apply_random a.G
      (fun u => a.measurable.apply_continuousLinearMap u) (a.b.meas f))
  have hs (f : H) : Measurable (fun z => state a (d.primary j z) f) :=
    (hh f).comp ((measurable_pi_apply 0).comp (d.trace_meas j))
  have hc : Continuous (fun p : Op × H => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
    ((hs f).prodMk (hc.comp_stronglyMeasurable
      ((d.velocity_meas j hE).prodMk (hs g).stronglyMeasurable)).measurable)

def sketch (a : Contact (Tape j) β) (x x' : UnitTorus) (R Q : ℝ) (f g : H)
    (u : ℕ → Tape j) : ℂ :=
  let Z := ⟪localState a (u 0) x R f, d.derivative u (localState a (u 0) x' R g)⟫_ℂ
  if ‖Z‖ ≤ Q then Z else 0

theorem sketch_meas (a : Contact (Tape j) β) (x x' : UnitTorus) (R Q : ℝ) (f g : H) :
    Measurable (d.sketch a x x' R Q f g) := by
  have hh (f : H) (x : UnitTorus) : Measurable (fun u : ℕ → Tape j =>
      localState a (u 0) x R f) := by
    have hc : Measurable (fun z => a.G z (a.b.V z f)) :=
      measurable_operator_apply_random a.G
        (fun u => a.measurable.apply_continuousLinearMap u) (a.b.meas f)
    exact measurable_const.sub ((cut_measurable x R).comp (hc.comp (measurable_pi_apply 0)))
  have he := (continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
    ((hh f x).prodMk (d.derivative_meas (hh g x')))
  exact he.ite (measurableSet_le he.norm measurable_const) measurable_const

theorem sketch_norm (a : Contact (Tape j) β) (x x' : UnitTorus) (R : ℝ)
    {Q : ℝ} (hQ : 0 ≤ Q) (f g : H) (u : ℕ → Tape j) :
    ‖d.sketch a x x' R Q f g u‖ ≤ Q := by
  unfold sketch
  dsimp only
  split
  · assumption
  · rwa [norm_zero]

theorem physical_eq (hj : j ≤ F.grid.k)
    (hy : y ∈ F.grid.arc j) (hE : MeasurableSet E) (he : E ⊆ d.home.safe j) (f g : H) :
    let a := d.home.readTape hj hy
    let b := d.home.contact hj hy
    Outer.Residual.entry a (d.primary j) (d.velocity j E) f g =ᵐ[ν₀]
      E.indicator (fun z => variation b (d.excess j z) z f g) := by
  intro a b
  filter_upwards [d.velocity_eq hj hE he] with z hz
  have hv : a.b.V (d.primary j z) = b.b.V z := by
    exact (d.home.play_current j z).trans (d.home.potential j z)
  have ha : a.T (d.primary j z) = b.T z := by
    ext1 u
    rw [a.screened_add,b.screened_add,hv]
    rfl
  have hi := a.inverse (d.primary j z)
  rw [ha] at hi
  have hh (f : H) : state a (d.primary j z) f = state b z f := by
    rw [Outer.Residual.state,Outer.Residual.state,hv,hi.unique (b.inverse z)]
  by_cases h : z ∈ E
  · rw [Outer.Residual.entry,hz,indicator_of_mem h,indicator_of_mem h,variation,variation,hh,hh]
  · rw [Outer.Residual.entry,hz,indicator_of_not_mem h,indicator_of_not_mem h,variation,
      ContinuousLinearMap.zero_apply,inner_zero_right]

end ShapeDrive
end ShapeGauges
end Critical.Shield.Method.Vary
end
