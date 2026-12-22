import PaperAlignment.PowerPeakPath
import Critical.AnnulusBallCrop
import Critical.MeterAbsolute

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot (ratioSource)
open Critical.Shield.Method.Vary.Gauge.Board.Green (ratioCold source_freeRatio marked_pairRatio)
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)}
  {α ρ : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
open Deep (Depth depth_pos)
variable {ζ₀ : Depth}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem threshold {I : RawInfo Ω} (h : Separate Wn φ v κ I)
    (hv : ObservedRecord Wn φ q m L B J rates v.p v.j)
    (hs : 0 < s) (hl : s ≤ v.radius) (hu : v.radius ≤ 2*s)
    (hno : ∀ F, ¬Challenge ζ₀ Wn φ m L B J rates D d κ v F s)
    (hE : ∃ T : Set (Tape v.j), MeasurableSet T ∧ E = m.data Wn φ v.p.i v.p.r v.j ⁻¹' T)
    (ha : E ⊆ flash v s (D+2) d) :
    let Ev := restore Wn ⁻¹' E
    (ν₀).real {z | Real.exp (-κ*v.p.i.length) <
      ((ν₀)[Ev.indicator (fun _ => (1:ℝ))|I.space]) z} ≤ Real.exp (-(48*ζ₀.val)*v.p.i.length) := by
  intro Ev
  obtain ⟨T,ht,he⟩ := hE
  have hm : MeasurableSet E := he ▸ ht.preimage (m.data_measurable Wn φ v.p.i v.p.r v.j)
  let a := Real.exp (-κ*v.p.i.length)
  let X := {z | a < ((ν₀)[Ev.indicator (fun _ => (1:ℝ))|I.space]) z}
  have hb : MeasurableSet Ev := hm.preimage (restore_measurable Wn)
  obtain ⟨hx,hp⟩ := conditional (μ := ν₀) (a := a) I.le hb
  obtain ⟨F,hF,hg⟩ := m.source_rebuild Wn φ v.p.i v.p.r v.j
  have hg' : F ⁻¹' (X ∩ Ev) ≤ᵐ[supply P] ((F ⁻¹' X) ∩ flash v s (D+2) d : Set (Space Ω)) := by
    filter_upwards [hg] with u hu
    rintro ⟨hu₁,hu₂⟩
    refine ⟨hu₁,ha ?_⟩
    change restore Wn (F u) ∈ E at hu₂
    rw [he,Set.mem_preimage,hu _ le_rfl] at hu₂
    rw [he]
    exact hu₂
  refine le_of_not_gt fun hlt => hno (F ⁻¹' X)
    ⟨hv,hs,hl,hu,h.transfer hx hF hg,?_,?_⟩
  · rw [hF.measureReal_preimage (I.le _ hx).nullMeasurableSet]
    exact hlt.le
  rw [hF.measureReal_preimage (I.le _ hx).nullMeasurableSet]
  refine hp.trans ?_
  rw [← hF.measureReal_preimage ((I.le _ hx).inter hb).nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hg')


end Critical.Shield.Spatial.PulsePeak
end

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot (ratioSource)
open Critical.Shield.Method.Vary.Gauge.Board.Green (ratioCold source_freeRatio marked_pairRatio)
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

open TopologicalSpace
theorem hot_measurable (a : Contact Z β) (x : UnitTorus) (s D d : ℝ) :
    MeasurableSet {z | Hot a z x s D d} := by
  let Y z := physicalHeatSmoothedKernel (ratioCold a) (a.field z)
  have hm (p : (UnitTorus × UnitTorus)) : Measurable fun z => Y z p := by
    let V := physicalHeatVector (L:=1) (ratioCold a)
    have hc : Continuous (fun w : UnitTorusL2 => ⟪V p.1,w⟫_ℂ) := continuous_const.inner continuous_id
    exact hc.measurable.comp (a.field_meas (V p.2))
  have hf (z : Z) : Continuous (Y z) := by
    let V := physicalHeatVector (L:=1) (ratioCold a)
    have hV : Continuous V := continuous_physicalHeatVector _
    exact (hV.comp continuous_fst).inner ((a.field z).continuous.comp (hV.comp continuous_snd))
  let e := denseSeq (UnitTorus × UnitTorus)
  let B (i : ℕ) := {z | dist (e i).1 x < D*s ∧ dist (e i).2 x < D*s ∧
    d < s^6*‖Y z (e i)‖}
  have hh : {z | Hot a z x s D d} = ⋃ i, B i := by
    ext z
    constructor
    · intro hz
      have ho : IsOpen {p : (UnitTorus × UnitTorus) | dist p.1 x < D*s ∧ dist p.2 x < D*s ∧
          d < s^6*‖Y z p‖} :=
        (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
          ((isOpen_lt (continuous_snd.dist continuous_const) continuous_const).inter
            (isOpen_lt continuous_const (continuous_const.mul (hf z).norm)))
      exact mem_iUnion.mpr ((denseRange_denseSeq (UnitTorus × UnitTorus)).exists_mem_open ho hz)
    intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨e i,hi⟩
  rw [hh]
  have measurableSet_const (P : Prop) : MeasurableSet {z : Z | P} := by
    by_cases h : P <;> simp [h]
  exact MeasurableSet.iUnion (fun i => (measurableSet_const _).inter
    ((measurableSet_const _).inter (measurableSet_lt measurable_const
      (measurable_const.mul (hm (e i)).norm))))


end Critical.Shield.Spatial.PulsePeak
end

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot (ratioSource)
open Critical.Shield.Method.Vary.Gauge.Board.Green (ratioCold source_freeRatio marked_pairRatio)
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)}
  {α ρ : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
open Deep (Depth depth_pos)
variable {ζ₀ : Depth}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem hot_congr {Z' : Type} [MeasurableSpace Z'] {y : Contact Z β}
    {y' : Contact Z' β} {z : Z} {z' : Z'} (ht : y.S = y'.S) (he : y.field z = y'.field z') :
    Hot y z x s D d ↔ Hot y' z' x s D d := by
  have hvec (p) : physicalHeatSmoothedKernel (ratioCold y) (y.field z) p =
      physicalHeatSmoothedKernel (ratioCold y') (y'.field z') p := by
    have hg : y.S*heatRatio = y'.S*heatRatio := by rw [ht]
    rw [he]
    have hh {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hr₀ : r = r') :
        physicalHeatSmoothedKernel hr (y'.field z') p =
        physicalHeatSmoothedKernel hr' (y'.field z') p := by subst r; rfl
    exact hh _ _ hg
  unfold Hot
  simp_rw [hvec]

omit [HeatRatio] in
theorem frozen_solution (ha : ObservedRecord Wn φ q m L B J rates a j) (hj : j ≤ a.r.k)
    (hN : 1 ≤ a.i.length) (h₁ : a.r.t j ≤ Real.exp t^2)
    {y : Contact (Space Ω) β} (hy : Reset.Solution a j t y) :
    Frozen a j (Real.exp t) y := by
  refine ⟨hy.phase,hy.symbol,?_,?_⟩
  · rw [Contact.S,time,hy.time]
  intro z ψ k g hg
  rw [hy.phase]
  have hn : (1:ℝ) ≤ (⌊a.i.length⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hN
  exact prepared ha.1.origin z hj (Real.exp_pos _)
    ((div_le_self (a.r.pos _).le (one_le_pow₀ hn)).trans h₁) g hg

variable [StandardBorelSpace Ω] [Nonempty Ω]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
theorem price_at (ha : ObservedRecord Wn φ q m L B J rates a j) (hj : j < a.r.k)
    (hN : 1 ≤ a.i.length) (h₁ : a.r.t j ≤ Real.exp t^2)
    (hl : Real.exp t ≤ Real.sqrt (a.r.t (j+1))) (hu : Real.sqrt (a.r.t (j+1)) ≤ 2*Real.exp t)
    {y : Contact (Space Ω) β} (hy : Reset.Solution a j t y)
    (Y : Contact (Tape j) β) (hY : Y.S = Real.exp t^2)
    (he : ∀ z, Y.field (m.data Wn φ a.i a.r j z) = courseField a j t z)
    (hκ : 0 < κ) (hp : m.padding φ a.i a.r 0 ≤ κ*Real.sqrt (a.r.t (j+1)))
    (hno : ∀ (v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B)) (F : Set (Space Ω)),
      v.p.i.length = a.i.length → ¬Challenge ζ₀ Wn φ m L B J rates D d κ v F (Real.exp t))
    (x u : UnitTorus) :
    let E := {z | Hot Y (m.restoredTape Wn φ a.i a.r j z) x (Real.exp t) D d}
    let I := rawInfo Wn (Metric.closedBall u (κ*Real.exp t))
    (ν₀).real {z | Real.exp (-κ*a.i.length) <
      ((ν₀)[E.indicator (fun _ => (1:ℝ))|I.space]) z} ≤ Real.exp (-(48*ζ₀.val)*a.i.length) := by
  intro E I
  let v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B) :=
    ⟨a,ha.1.origin,j,hj,(a.r.tiles j).label x,fun i hi => (ha.2.1 i hi).safe⟩
  have h₀ : Separate Wn φ v κ I := raw_separate Wn φ v u hκ hp (mul_le_mul_of_nonneg_left hl hκ.le)
  let A := {z | Hot Y z x (Real.exp t) D d}
  refine threshold (v:=v) (I:=I) (ζ₀:=ζ₀) (D:=D) (d:=d) h₀ ha (Real.exp_pos _) hl hu (fun F => hno v F rfl)
    (E:=m.data Wn φ a.i a.r j ⁻¹' A) ⟨A,hot_measurable Y x _ D d,rfl⟩ ?_
  intro z hz
  have hfr := frozen_solution ha hj.le hN h₁ hy
  have hhot : Hot y z x (Real.exp t) D d :=
    (hot_congr (y:=Y) (y':=y) (z:=m.data Wn φ a.i a.r j z) (z':=z) (x:=x) (D:=D) (d:=d) (s:=Real.exp t) (hY.trans hfr.time.symm) ((he z).trans (congrFun hy.field_eq z))).mp hz
  obtain ⟨p,h₁,h₂,hp⟩ := hhot
  have hx : dist x v.site.z ≤ v.radius := (a.r.tiles j).near x
  have hf (w : UnitTorus) (hw : dist w x < D*Real.exp t) : dist w v.site.z < (D+2)*Real.exp t :=
    (dist_triangle w x _).trans_lt ((add_lt_add_of_lt_of_le hw (hx.trans hu)).trans_eq (by ring))
  exact ⟨y,hfr,p,hf _ h₁,hf _ h₂,hp⟩

end Critical.Shield.Spatial.PulsePeak
end
