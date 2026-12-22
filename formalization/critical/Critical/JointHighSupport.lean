import Critical.JointHighExclusion
import Critical.AlarmMassSupport

/-! A quiet neighbourhood gives an exact identity of the two frozen
operators on vectors supported in the interior ball. This uses the
actual painted amplitude and the support of the truncated heat. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Set Point.High Classical

variable {b : Look Ω m} {K : ℝ} {R : ℝ} {f : UnitTorusL2}

private theorem identical {N τ n : ℝ} (hn : 0 < n) (r : Mesh q.setup N τ)
    (a : RealAxis.HeatSymbol) (d : Sample (Space Ω)) (j : ℕ) (u : Space Ω)
    (x : UnitTorus) (hf : Inside f x R) :
    let l := ((m.rule W r a n).flow r hn d).layer d j
    let w := Real.sqrt (r.t (j+1))
    (∀ k, dist x ((r.tiles j).center k) ≤ R + 2*w →
      ¬m.alarm r a n j l.start ((r.tiles j).center k) u) →
      l.U (fun _ => true) u f = 0 := by
  intro l w hx
  let p := ((m.rule W r a n).paint r hn d).masks r
  let b := p.cell j
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have ht : Screen.Truncated (l.full u) n :=
    ⟨rfl,_,l.measurable,l.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
  have hs : MeasurableSet (testing R x) := measurableSet_closedBall
  have he : MeasurableSet (testing (R+w) x) := measurableSet_closedBall
  have hg : Inside (l.Φ f) x (R+w) := (ht.spread hs he (by
    intro z hz y hy
    have hz' : R+w < dist z x := lt_of_not_ge hz
    have hy' : dist y x ≤ R := hy
    change w/10 ≤ dist z y
    linarith only [dist_triangle z y x,hz',hy',hw])).vanish f hf
  have hk : b.K (fun _ => true) u (l.Φ f) = 0 := by
    apply Lp.ext
    filter_upwards [hg,b.apply_ae (fun _ => true) u (l.Φ f),
      Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy hu h₀
    rw [hu,h₀]
    by_cases h : y ∈ testing (R+w) x
    · have h₀ : b.m u y = 0 := by
        by_contra ht
        let k := (r.tiles j).label y
        have h₁ : dist y ((r.tiles j).center k) ≤ w := (r.tiles j).near y
        have h₂ : dist x ((r.tiles j).center k) ≤ R + 2*w := by
          change dist y x ≤ R+w at h
          linarith only [h,dist_comm y x,dist_triangle x y ((r.tiles j).center k),h₁]
        exact hx k h₂ (m.alarms W r a hn d j k (show u ∈ b.event k from ⟨y,rfl,ht⟩))
      simp [h₀]
    · simp [hy h]
  change ((l.M/l.t:ℝ):ℂ) • l.Φ.adjoint (b.K (fun _ => true) u (l.Φ f)) = 0
  rw [hk,map_zero,smul_zero]

theorem Valid.quiet (h : b.Valid W φ L B J rates e K)
    {ω : Space Ω} (hω : ω ∉ b.alarms) (hf : Inside f b.u R)
    {j : ℕ} (hj : j < b.j)
    (hr : R + 2*Real.sqrt (b.a.r.t (j+1)) < b.N^23*Real.sqrt (b.a.r.t (j+1))) :
    (b.a.pre (j+1)).V ω f = (b.a.pre j).V ω f := by
  have hh (k) (hk : dist b.u ((b.a.r.tiles j).center k) ≤ R + 2*Real.sqrt (b.a.r.t (j+1))) :
      ω ∉ (b.a.site j k).event := fun h =>
    hω (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,
      mem_iUnion₂.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.trans_lt hr⟩,h⟩⟩)
  obtain ⟨N,i,c,x,G,hG,hn,r,_,_,_,_,_,he⟩ := h.record.origin
  rw [he] at hh ⊢
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let g := (m.rule W r a ⌊i.length⌋₊).flow r hn d
  have hh' := identical (m := m) (W := W) hn r a d j ω b.u hf hh
  change ((g.layer d (j+1)).start.V ω) f = ((g.layer d j).start.V ω) f
  rw [Flow.next,CutLayer.sample,ContinuousLinearMap.add_apply,hh',add_zero]

end PointCut.Look
end Critical.Shield.Method
