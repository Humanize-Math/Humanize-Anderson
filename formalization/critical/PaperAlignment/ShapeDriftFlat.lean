import Critical.SpatialKernelMoving
import PaperAlignment.ShapeMasksPaid

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance instDriftFlatOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance instDriftFlatP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 665000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {χ : ℕ → UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {i j : ℕ}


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
theorem Silent.vary_localized {z : ℕ → Space Ω} (h : Silent v z)
    (hr : ∀ n, (v n).p.Origin Wn (χ n) L B) (b : Sparse Wn v z)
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


theorem Silent.vary_vanish {z : ℕ → Space Ω} (h : Silent v z)
    (hr : ∀ n, (v n).p.Origin Wn (χ n) L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    {x : Series v z} {a : TestingScale (windows v z)} {raw : Bool}
    (hm : x.Mobile 0 a raw) (k : RareWeakPDETest) (i : ℕ) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).half Wn (b.regular p.2) (z p.2) i
      (x.distorted 0 a raw p k.asLp)) rareIteratedLimit (𝓝 0) := by
  obtain ⟨c,hc⟩ := compact_lens k
  refine (b.half_zero i (hm.cuts c k.asLp)).congr' ?_
  filter_upwards [iterated_second.eventually (h.vary_localized hr b hj c i)] with p hp
  rw [hc,map_sub,hp,sub_zero]

theorem Silent.vary_cost {a : TestingScale (windows v z)} {raw : Bool}
    (h : Silent v z) (hr : ∀ n, (v n).p.Origin Wn (χ n) L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hm : r.Mobile 0 a raw) (f : EuclideanRealL2) (k : RareWeakPDETest) (i : ℕ) :
    Tendsto (r.cost 0 f a raw k i) rareIteratedLimit (𝓝 0) := by
  let C := Real.sqrt q.setup.M / (shrink q*shrink q^(0+i))
  have he := (h.vary_vanish hr b hj hm k (0+i)).norm.mul_const
    (C*((10*q.setup.δ)⁻¹*‖f‖))
  rw [norm_zero,zero_mul] at he
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) he)
  rw [r.vary_cost_half 0 f a raw hr b]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (((v p.2).half Wn (b.regular p.2) (z p.2) (0+i)).le_of_opNorm_le
    ((v p.2).half_norm _ _ _) _).trans (mul_le_mul_of_nonneg_left (r.bound _ _ _)
      (div_nonneg (Real.sqrt_nonneg _) (by have := shrink_pos q; positivity)))

private theorem drift_scalar_finish {u w f : ℝ} {D L B V F E : ℕ × ℕ → ℝ}
    (hD : Tendsto D rareIteratedLimit (𝓝 u)) (hL : Tendsto L rareIteratedLimit (𝓝 w))
    (hB : Tendsto B rareIteratedLimit (𝓝 0)) (hV : Tendsto V rareIteratedLimit (𝓝 0))
    (hF : Tendsto F rareIteratedLimit (𝓝 f)) (hE : Tendsto E rareIteratedLimit (𝓝 0))
    (he : ∀ p, D p + L p = F p - B p + V p + E p) :
    u+w=f := by
  have ha := ((hF.sub hB).add hV).add hE
  have hh := tendsto_nhds_unique ((hD.add hL).congr' (.of_forall he)) ha
  linarith only [hh]

set_option maxHeartbeats 550000 in
theorem Silent.vary_test {a : TestingScale (windows v z)} {raw : Bool}
    (h : Silent v z) (hr : ∀ n, (v n).p.Origin Wn (χ n) L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (hm : r.Moving 0 f a raw 0) (k : RareWeakPDETest) :
    ⟪k.negativeLaplacianAsLp,r.R 0 f⟫_ℝ +
      ⟪k.asLp,rareEuclideanCorrection zero_lt_one (r.R 0 f)⟫_ℝ = ⟪k.asLp,f⟫_ℝ := by
  have hp := hm.potential k
  have he : (∫ y, (0:EuclideanRealL2) y*k.value y*(r.R 0 f) y) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with y hy
    rw [hy,Pi.zero_apply,zero_mul,zero_mul]
  rw [he] at hp
  have hc := dominated_cells (g := fun _ => 0) (h.vary_cost hr b hj hm.toMobile f k) (hm.bound k)
  rw [tsum_zero] at hc
  refine drift_scalar_finish (r.test_kinetic hg a 0 f k)
    (r.test_correction hg a 0 f k zero_lt_one r.current)
    hc hp (a.forcing k f) (hm.defect k) ?_
  intro p
  exact (r.track p.2).test 0 p.1 f raw (hr p.2) (a.test k p)

theorem Silent.vary_equation (h : Silent v z)
    (hr : ∀ n, (v n).p.Origin Wn (χ n) L B) (b : Sparse Wn v z)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (hm : r.Moved 0 f 0) (k : RareWeakPDETest) :
    ⟪k.negativeLaplacianAsLp,r.R 0 f⟫_ℝ +
      ⟪k.asLp,rareEuclideanCorrection zero_lt_one (r.R 0 f)⟫_ℝ = ⟪k.asLp,f⟫_ℝ := by
  obtain ⟨ρ,hρ,_,_,⟨a⟩⟩ := hm
  exact (h.sub hρ).vary_test (χ:=χ ∘ ρ) (fun n => hr (ρ n)) (b.sub hρ)
    (hj.comp hρ.tendsto_atTop) (hg.sub hρ) a k

namespace ApproxLift
variable {X Y U V : ℕ → UnitTorusL2} {g : EuclideanRealL2}
theorem vary_tracks (h : ApproxLift (windows v z) X f)
    (hr : ∀ n, (v n).p.Origin Wn (χ n) L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hv : Tendsto (fun n => V n - ((r.track n).u 0 g : UnitTorusL2)) atTop (𝓝 0))
    (hy : ApproxLift (windows v z) Y (r.R 0 g)) :
    Tendsto (fun n => ⟪X n,V n-Y n⟫_ℂ) atTop (𝓝 0) := by
  let w := windows v z
  let u n := ((r.track n).u 0 g : UnitTorusL2)
  let y n := (w n).view.adjoint (r.R 0 g)
  have he : ApproxLift w y (r.R 0 g) := by
    simp only [ApproxLift,y,sub_self]
    exact tendsto_const_nhds
  refine h.weak_pair (U := fun n => u n-y n)
    (C := (10*q.setup.δ)⁻¹*‖g‖ + ‖r.R 0 g‖) ?_ ?_ ?_ ?_
  · intro n
    unfold u y
    rw [map_sub,(r.track n).u_real (hr n),(w n).lift_real]
  · intro n
    exact (norm_sub_le _ _).trans (add_le_add (r.bound _ _ _) ((w n).lift_norm _))
  · have hh := ((r.limits 0).weak f g).sub
      ((tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) (he.view hp))
    rw [sub_self] at hh
    simpa only [map_sub,inner_sub_right] using hh
  · unfold ApproxLift at hy
    have hh := hv.sub hy
    rw [sub_zero] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    dsimp only [u,y,w]
    abel

end ApproxLift


variable {Y : ℕ → Contact (Space Ω) β} {X : ℕ → UnitTorus} {ξ : Coordinates 4}
  {ρ : ℕ → ℝ}
namespace MovingSlots
variable (a : MovingSlots v ρ Y τ)
include a

theorem vary_inverse (s : TestingScale (windows v z))
    (hr : ∀ n, (v n).p.Origin Wn (χ n) L B) (r : Series v z) (f : EuclideanRealL2) :
    ApproxLift (windows v z) (fun n => changeTerm (Y n) (v n).time ((r.track n).u 0 f))
      (slotCorrection a.positive (r.R 0 f)) := by
  have hc : ApproxLift (windows v z) (fun n =>
      (v n).time • Screen.corr (v n).p.a (Y n).S ((r.track n).u 0 f))
      (rareEuclideanCorrection (mul_pos (by norm_num : (0:ℝ)<4) a.positive) (r.R 0 f)) :=
    r.vary_compact hr a.matrices s 0 f (fun n => (Y n).positive) _ a.ratio
  have hd : ApproxLift (windows v z) (fun n =>
      (v n).time • Screen.corr (v n).p.a (v n).time ((r.track n).u 0 f))
      (rareEuclideanCorrection zero_lt_one (r.R 0 f)) :=
    r.vary_compact hr a.matrices s 0 f (s := fun n => (v n).time)
      (fun n => (v n).p.r.pos _) zero_lt_one r.current
  simp_rw [changeTerm,show ∀ n, (Y n).a = (v n).p.a from fun n => (a.frozen n).symbol]
  exact hc.sub hd

theorem vary_solution (ht : TalentiSharpSobolev4) (h : FlatLimit r)
    (s : TestingScale (windows v z)) (hr : ∀ n, (v n).p.Origin Wn (χ n) L B)
    (p : Point.High.Probe τ ξ)
    (ha : ApproxLift (windows v z) (fun n => adapted (Y n) (v n).time (X n)) p.P)
    (hb : ApproxLift (windows v z) (fun n => freeVector (Y n) (v n).time (X n)) p.K) :
    Tendsto (fun n => response (Y n) (z n) (v n).time (X n) -
      ((r.track n).u 0 p.P : UnitTorusL2)) atTop (𝓝 0) := by
  have hx := a.vary_inverse s hr r p.P
  rw [h.heat ht a.positive p] at hx
  have hh := hx.sub (a.correct s.period hb)
  rw [sub_self] at hh
  unfold ApproxLift at ha hh
  simp only [map_zero,sub_zero] at hh
  have hc := (ha.norm.add hh.norm).const_mul β⁻¹
  rw [norm_zero,add_zero,mul_zero] at hc
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hc)
  exact (a.frozen n).response_bound (a.upper n) (r.track n) (X n) p.P

end MovingSlots
variable {X' : ℕ → UnitTorus}

theorem MovingSlots.vary_limit (a : MovingSlots v ρ Y τ) (h : FlatLimit r)
    (ht : TalentiSharpSobolev4) (h₀ : Sparse Wn v z)
    (hr : ∀ n, (v n).p.Origin Wn (χ n) L B) (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hx : NearSite v X) (hx' : NearSite v X') :
    Tendsto (fun n => (Y n).S^2 *
      ‖(Y n).rawKernel (le_refl (1/4:ℝ)) (z n) (X n,X' n)‖) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period h₀.large (fun n => (hr n).high)
  let s := r.testing hp hj 0 (le_refl (0:ℝ))
  obtain ⟨ξ,hh⟩ := hx
  obtain ⟨ξ',hh'⟩ := hx'
  obtain ⟨l,hl,hl'⟩ := adapted_lifts (z := z) h₀.small a.matrices a.frozen a.lower
    a.upper a.temperature a.ratio hh
  obtain ⟨p,hp',hk'⟩ := adapted_lifts (z := z) h₀.small a.matrices a.frozen a.lower
    a.upper a.temperature a.ratio hh'
  have ha := a.load hp l hl hl'
  have hb := a.vary_solution ht h s hr p hp' hk'
  rw [← h.heat ht a.positive p] at hk'
  have hc := ha.vary_tracks hr hp hb hk'
  refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    (fun n => raw_bound _ _ (a.upper n) _ _) ?_
  simpa only [norm_zero] using hc.norm

end Critical.Shield.Spatial
end
