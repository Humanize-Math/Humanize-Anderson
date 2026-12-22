import Critical.SpatialKernelEmpty
import Critical.AlarmMaskLens

/-! On silent trajectories each fixed previous square root of
a correction vanishes on a compactly supported test. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 150000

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

theorem active_relaxed (b : Visit (law P : Measure (Space Ω)) scope)
    (hr : b.p.Origin Wn φ L B) (hv : Regular b.p) (j : ℕ) (u : Fin (b.p.r.tiles j).n) :
    b.active Wn hv j u ⊆ (b.p.site j u).relaxed := by
  apply Set.Subset.trans _ (b.p.site j u).included
  rcases b with ⟨p,hp,l,hl,v,hs⟩
  change p.Origin Wn φ L B at hr
  obtain ⟨N,i,c,x,G,hG,hn,r,_,_,_,_,_,rfl⟩ := hr
  exact m.alarms Wn r (matrixHeat G hG) hn
    (sample φ (Seed.copy Wn 0) B i c (matrixKinetic G hG)) j u

theorem Silent.localized {z : ℕ → Space Ω} (h : Silent v z)
    (hr : ∀ n, (v n).p.Origin Wn φ L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (c : Lens) (i : ℕ) :
    ∀ᶠ n in atTop, ∀ u, (v n).half Wn (b.regular n) (z n) i
        ((v n).localizer c u) = 0 := by
  let a := shrink q*shrink q^i
  have ha : 0 < a := mul_pos (shrink_pos _) (pow_pos (shrink_pos _) i)
  filter_upwards [h i,hj.eventually (eventually_gt_atTop i),
    b.large.eventually (eventually_gt_atTop (c.width/a+2)),
    b.large.eventually (eventually_ge_atTop 2)] with n hn hi hN h₂
  intro u
  let s := v n
  let T := s.half Wn (b.regular n) (z n) i
  have hl : s.radius*c.width + 2*s.cellRadius i < s.p.i.length*s.cellRadius i := by
    have hh : c.width < (s.p.i.length-2)*a :=
      (div_lt_iff₀ ha).mp (by change c.width/a + 2 < s.p.i.length at hN; linarith only [hN])
    have hd := mul_lt_mul_of_pos_left hh s.radius_pos
    have hx : 0 ≤ s.p.i.length-2 := sub_nonneg.mpr h₂
    linarith only [hd,mul_le_mul_of_nonneg_left
      (show s.radius*a ≤ s.cellRadius i from (s.cellRadii hi).1) hx]
  change T (s.localizer c u) = 0
  rw [← slice_sum (s.cover i) (T (s.localizer c u))]
  refine Finset.sum_eq_zero fun k _ => s.quiet (b.regular n) (z n) i k ?_ _
    (s.inside_localizer c u) hl
  classical
  intro hk
  obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
  exact hn (Set.mem_iUnion₂.mpr
    ⟨k,hk,active_relaxed s (hr n) (b.regular n) (s.prev i) _ he⟩)

theorem compact_lens (k : RareWeakPDETest) : ∃ c : Lens, c.act k.asLp = k.asLp := by
  obtain ⟨c,_,_,_,_,hc,_⟩ := mask_lens k
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [c.action k.asLp,(MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value)]
    with x hx hy
  change k.asLp x = k.value x at hy
  rw [hx,hy,mul_comm,hc]

theorem Silent.vanish {z : ℕ → Space Ω} (h : Silent v z)
    (hr : ∀ n, (v n).p.Origin Wn φ L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    {x : Series v z} {a : TestingScale (windows v z)} {raw : Bool}
    (hm : x.Mobile 0 a raw) (k : RareWeakPDETest) (i : ℕ) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).half Wn (b.regular p.2) (z p.2) i
      (x.distorted 0 a raw p k.asLp)) rareIteratedLimit (𝓝 0) := by
  obtain ⟨c,hc⟩ := compact_lens k
  refine (b.half_zero i (hm.cuts c k.asLp)).congr' ?_
  filter_upwards [iterated_second.eventually (h.localized hr b hj c i)] with p hp
  rw [hc,map_sub,hp,sub_zero]
end Critical.Shield.Spatial
