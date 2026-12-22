import Critical.SpatialKernelPeak

/-! A finite-radius event can test the quarter kernel without
inspecting the exterior noise. It contains every peak above the
original threshold and implies a peak above a relaxed threshold. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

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

open TopologicalSpace

theorem peak_measurable (Y : Z → Edge → ℂ) (hm : ∀ p, Measurable (fun z => Y z p))
    (hf : ∀ z, Continuous (Y z)) (x : UnitTorus) (s D d : ℝ) :
    MeasurableSet {z | Peak (Y z) x s D d} := by
  let e := denseSeq Edge
  let B (i : ℕ) := {z | dist (e i).1 x < D*s ∧ dist (e i).2 x < D*s ∧
    d < s^4*‖Y z (e i)‖}
  have hh : {z | Peak (Y z) x s D d} = ⋃ i, B i := by
    ext z
    constructor
    · intro hz
      have ho : IsOpen {p : Edge | dist p.1 x < D*s ∧ dist p.2 x < D*s ∧
          d < s^4*‖Y z p‖} :=
        (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
          ((isOpen_lt (continuous_snd.dist continuous_const) continuous_const).inter
            (isOpen_lt continuous_const (continuous_const.mul (hf z).norm)))
      exact mem_iUnion.mpr ((denseRange_denseSeq Edge).exists_mem_open ho hz)
    intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨e i,hi⟩
  rw [hh]
  have measurableSet_const (P : Prop) : MeasurableSet {z : Z | P} := by
    by_cases h : P <;> simp [h]
  exact MeasurableSet.iUnion (fun i => (measurableSet_const _).inter
    ((measurableSet_const _).inter (measurableSet_lt measurable_const
      (measurable_const.mul (hm (e i)).norm))))

theorem peak_cut (hA : 1 ≤ A) (hD : 0 < D) (hs : 0 < s) (hd : 0 < d)
    (hR : A ≤ R) (hcost : C*Real.exp (-(c*R)) ≤ d/4) {Y : Tape j → Edge → ℂ}
    (hy : LocalKernel Y s A C c) (hf : ∀ z, Continuous (Y z))
    (hj : j < a.r.k) (hw : Real.sqrt (a.r.t (j+1)) ≤ 2*s)
    (hp : m.padding φ a.i a.r j ≤ A*s) (x : UnitTorus)
    (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ E, Reads Wn φ a x (2*(R+D)*s) E ∧
      (∀ z, Peak (Y (m.data Wn φ a.i a.r j z)) x s D d → z ∈ E) ∧
      (∀ z ∈ E, Peak (Y (m.data Wn φ a.i a.r j z)) x s D (d/4)) := by
  let F := completeAt j x ((R+D)*s)
  have hr := zero_lt_one.trans_le (hA.trans hR)
  have hpos : 0 < (R+D)*s := by positivity
  have he (z : Tape j) (p : Edge) (h : dist p.1 x < D*s) :
      s^4*|‖Y z p‖-‖Y (F z) p‖| ≤ d/4 := by
    have hh : matchOn j z (F z) x ((R+D)*s) := by
      intro l u hu
      exact congrArg (fun f : RegionalNoiseSample (testing ((R+D)*s) x) => f ⟨u,hu⟩)
        (congrFun (completeAt_inside j x hpos z).symm l)
    have h₁ := hy.localize (mul_le_mul_of_nonneg_right hR hs.le)
      (hh.shrink (y := p.1) (by linarith only [h])) p.2
    rw [mul_div_cancel_right₀ _ hs.ne'] at h₁
    exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)).trans
      (h₁.trans hcost)
  let U := {z : Tape j | Peak (Y (F z)) x s D (d/2)}
  refine ⟨m.data Wn φ a.i a.r j ⁻¹' U,.inr ⟨j,hj,?_,?_,U,?_,rfl,?_⟩,?_,?_⟩
  · exact hw.trans (mul_le_mul_of_nonneg_right (by linarith only [hA,hR,hD]) hs.le)
  · exact hp.trans (mul_le_mul_of_nonneg_right (by linarith only [hA,hR,hD]) hs.le)
  · exact (peak_measurable Y hy.meas hf x s D (d/2)).preimage
      (completeAt_measurable _ _ _)
  · intro u v huv hu
    have h : F u = F v := by
      apply completeAt_local j x hpos
      funext l
      refine ContinuousMap.ext fun z => huv _ z.val ?_
      rw [mul_assoc]
      exact z.property
    change Peak (Y (F v)) x s D (d/2)
    rw [← h]
    exact hu
  · rintro z ⟨p,hp,hq,h⟩
    let u := m.data Wn φ a.i a.r j z
    refine ⟨p,hp,hq,?_⟩
    have hv := he u p hp
    rw [← abs_of_nonneg (show 0 ≤ s^4 by positivity),← abs_mul,abs_le] at hv
    unfold u at hv
    linarith only [h,hd,hv.2]
  · rintro z ⟨p,hp,hq,h⟩
    refine ⟨p,hp,hq,?_⟩
    have hv := he (m.data Wn φ a.i a.r j z) p hp
    rw [← abs_of_nonneg (show 0 ≤ s^4 by positivity),← abs_mul,abs_le] at hv
    linarith only [h,hv.1]

end Critical.Shield.Spatial
