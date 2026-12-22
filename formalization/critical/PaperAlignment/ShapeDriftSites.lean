import Critical.SpatialKernelModel
import Critical.SpatialSites
import PaperAlignment.ShapeAlarmQuarter

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance instDriftStable : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N L B c R γ H κ ξ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem shape_stability_origin (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {φ : UnitTorusMollifier} {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      (physical W φ m L B N i c x hG hn r).Origin W φ L B →
      m.wellPlaced i r hn hG c R := by
  obtain ⟨b,K,hb',hs⟩ := prof
  obtain ⟨α,D,hα,_,hc⟩ := Decay.matrix_cost
  obtain ⟨U,hU,hu⟩ := m.physical_stability K hα hb' D
  obtain ⟨T,ht⟩ := q.setup.good
  have hπ : ∀ᶠ w : ℝ in 𝓝[>] 0, 2*Real.pi*w ≤ 1 := by
    have hh : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1/(2*Real.pi) :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    filter_upwards [hh] with w hw
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hw).le
  refine ⟨U,hU,?_⟩
  filter_upwards [eventually_ge_atTop T,fits q.setup m.width.B,meshes hs q.setup,meshes hπ q.setup]
    with N hN hfit hv hw φ i c x G hG hn r hp
  have hi : N ≤ i.length := hp.start.low
  obtain ⟨hd,hm⟩ := m.recover_origin W φ i r hn hG hp
  exact hu i r (matrixKinetic G hG) hG hn (hfit i hi) (ht N hN i hi) hl hb hm rfl hd
    (by
      intro k hk f hf
      obtain ⟨H',hH',hh⟩ := hf.matrix (G := G) (hG := hG)
      rw [hh]
      intro ψ κ hψ hκ
      exact hc hH' (Real.sqrt_pos.mpr (r.pos _))
        (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit _ hk⟩) (hw r k hk) hψ hκ) (hv r)

end Critical.Shield.Method

namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance instDriftSites : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance instDriftSitesP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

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
open TwoLoop.Return.FinitePart (segment)
theorem segment_sites (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup)
    (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m},
      a.N = N → a.Origin Wn (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) L B → Sites Wn (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) a D := by
  obtain ⟨R,hr,h⟩ := m.shape_stability_origin Wn prof hl hb
  let δ₀ := TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩
  have hs := m.separation_pos δ₀ L B
  let D := 2*R + m.separation δ₀ L B + 1
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [h] with N hN
  intro tₛ htₛ a he ho
  let φ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  obtain ⟨M,i,c,ξ,G,hG,hn,r,ht,hb',hp,hm,hx,rfl⟩ := ho
  change M = N at he
  subst M
  have hw := hN (φ:=φ) (c := c) (x := ξ) hG hn r ⟨N,i,c,ξ,G,hG,hn,r,ht,hb',hp,hm,hx,rfl⟩
  intro l hj u
  change l < r.k at hj
  let v := Real.sqrt (r.t (l+1))
  have hv : 0 < v := Real.sqrt_pos.mpr (r.pos _)
  let y := (r.tiles l).center u
  let d := matrixKinetic G hG
  let f := matrixHeat G hG
  refine ⟨m.major Wn φ i r B c d f hn l y (R*v),
    ?_,
    m.major_loose Wn φ i r B c d f hn l (mul_pos hr hv) (hw l hj y),
    .inr ⟨l,hj,?_,?_,?_⟩⟩
  · intro z hz
    refine m.active_major Wn φ i r B c d f hn l u (mul_pos hr hv) (hw l hj y) ?_
    let F := m.rule Wn r f ⌊i.length⌋₊
    let d₀ := original Wn φ i B c d
    change ∃ v, (r.tiles l).label v = u ∧
      F.m l (((F.flow r hn d₀).layer d₀ l).start) z v ≠ 0 at hz
    change ∃ v, (r.tiles l).label v = u ∧ (F.paint r hn d₀).m l z v ≠ 0
    rw [F.equation]
    exact hz
  · exact le_mul_of_one_le_left hv.le (by unfold D; linarith only [hr,hs])
  · have hh := m.separation_bound φ i r hl hb le_rfl l hj
    rw [show m.separation φ L B = m.separation δ₀ L B from rfl] at hh
    change m.padding φ i r l ≤ D*v
    unfold D v
    unfold v at hv
    linarith only [hh,m.cellRadius_pos r zero_lt_one l,hv,mul_pos hr hv,mul_pos hs hv]
  · refine m.localized_major Wn φ i r B c d f hn le_rfl (mul_pos hr hv)
      (Metric.closedBall_subset_closedBall ?_)
    change 2*(R*v) ≤ D*v
    unfold D
    linarith only [hv,mul_pos hs hv]


open Method.MeanPath
theorem segment_represented (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (prof : m.Profiles) (L B : ℝ) :
    ∃ A C c : ℝ, 1 ≤ A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ N in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {J T} {j i : ℕ}, a.N = N →
      AdmissibleRecord Wn (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a T j → a.τ ≤ quarterTime T i →
      Represented Wn (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) a (lastAt a.r j (stepRadius T i ^ 2)) (stepRadius T i) A C c := by
  obtain ⟨A,C,c,hA,hC,hc,h⟩ := m.segment_quarter_locality Wn φ ψ q (L := L) (B := B) prof
  refine ⟨A,C,c,hA,hC,hc,?_⟩
  filter_upwards [h] with N hn
  intro tₛ htₛ a J T j i hN ho hf hi
  let φ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  suffices hh : ∀ u : SectionAt a.r,
      Represented Wn φ a u.k (Real.sqrt (time u.s)) A C c by
    have hw : Real.sqrt (time (earlier hf hi).s) = stepRadius T i := by
      rw [earlier,time,neg_neg,Real.exp_log (step_pos T i),Real.sqrt_sq (step_pos T i).le]
    have he := hh (earlier hf hi)
    rwa [hw] at he
  intro u
  obtain ⟨M,p,r,h,ht,hp,hd,_,_,_,rfl⟩ := ho
  change M = N at hN
  subst M
  let k := u.k-1
  let y := m.tapeContact Wn φ q p r h ht hp hd u k
  obtain ⟨ha,hb⟩ := hn htₛ p r h ht hp hd u
  have hj : k < r.k := prior_index Wn φ q p r h u
  have hw : r.t (k+1) ≤ 2^2*time u.s := by
    refine (r.drift _ hj).2.trans ?_
    have hl := (r.increasing (show k ≤ u.k from Nat.sub_le _ _) u.stop).trans u.before
    exact mul_le_mul (by linarith only [q.setup.small]) hl (r.pos _).le (by norm_num)
  refine ⟨k,hj,Real.sqrt_le_iff.mpr ⟨by have := time_pos u.s; positivity,by rw [mul_pow,Real.sq_sqrt (time_pos u.s).le]; exact hw⟩,ha,_,hb,?_,?_⟩
  · intro z
    exact continuous_physicalHeatSmoothedKernel y.strip_pos _
  intro w hw z
  have hu : time u.s = (Real.sqrt (time u.s))^2 := (Real.sq_sqrt (time_pos _).le).symm
  refine same_entry (v := y) hw.symbol (hw.time.trans hu.symm) ?_
  rw [hw.phase]
  let d := p.kinetic
  let g := Readout.reference p
  let hl := h.good.2.1.1
  change (m.prior Wn r g hl (original Wn φ p.i B p.c d) u.k).A z =
    (m.startAt p.i r B p.c d g hl (u.k-1) u.k).A (m.data Wn φ p.i r (u.k-1) z)
  cases u.k with
  | zero => rfl
  | succ k => exact (m.same_sample Wn φ p.i r B p.c d g hl k z (fun _ => true)).symm

end Critical.Shield.Spatial

end
