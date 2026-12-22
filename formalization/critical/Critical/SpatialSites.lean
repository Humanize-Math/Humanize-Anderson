import Critical.SpatialPackets
import Critical.JointOrigin

/-! A local majorant of the activation in each individual cell.
Its input radius and the padding for its last coordinate are both
bounded by a fixed multiple of the cell radius. -/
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


theorem Reads.move {y : UnitTorus} (he : Reads Wn φ a x s E)
    (hs : s + dist x y ≤ t) : Reads Wn φ a y t E := by
  rcases he with h|⟨l,hl,hr,hp,U,hU,hu,h⟩
  · exact .inl h
  have hh : s ≤ t := (le_add_of_nonneg_right dist_nonneg).trans hs
  refine .inr ⟨l,hl,hr.trans hh,hp.trans hh,U,hU,hu,?_⟩
  intro u v huv
  exact h u v (fun k z hz => huv _ z ((dist_triangle z x y).trans
    ((add_le_add_right (Metric.mem_closedBall.mp hz) _).trans hs)))

def Sites (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (D : ℝ) : Prop :=
  ∀ l < a.r.k, ∀ u : Fin (a.r.tiles l).n, ∃ E : Set (Space Ω),
    (Reset.sheet Wn a ⌊a.i.length⌋₊ l).event u ⊆ E ∧
    E ⊆ (a.site l u).relaxed ∧ Reads Wn φ a ((a.r.tiles l).center u)
      (D*Real.sqrt (a.r.t (l+1))) E

theorem sites (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m},
      a.N = N → a.Origin Wn φ L B → Sites Wn φ a D := by
  obtain ⟨R,hr,h⟩ := m.stability_origin Wn φ prof hl hb
  have hs := m.separation_pos φ L B
  let D := 2*R + m.separation φ L B + 1
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [h] with N hN
  intro a he ho
  obtain ⟨M,i,c,ξ,G,hG,hn,r,ht,hb',hp,hm,hx,rfl⟩ := ho
  change M = N at he
  subst M
  have hw := hN (c := c) (x := ξ) hG hn r ⟨N,i,c,ξ,G,hG,hn,r,ht,hb',hp,hm,hx,rfl⟩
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
    change m.padding φ i r l ≤ D*v
    unfold D v
    unfold v at hv
    linarith only [hh,m.cellRadius_pos r zero_lt_one l,hv,mul_pos hr hv,mul_pos hs hv]
  · refine m.localized_major Wn φ i r B c d f hn le_rfl (mul_pos hr hv)
      (Metric.closedBall_subset_closedBall ?_)
    change 2*(R*v) ≤ D*v
    unfold D
    linarith only [hv,mul_pos hs hv]

end Critical.Shield.Spatial
