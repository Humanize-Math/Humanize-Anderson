import Critical.JointOffVelocities
import Critical.AlarmMassInserted

/-! A whole compressed form is unchanged if no label near its support
is active. The event used for the union bound is the actual decision
event at the physical site. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β N τ n : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Seed.Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem inactive {R : ℝ} (u : Tape j) (x : UnitTorus) (f : UnitTorusL2)
    (hf : Inside f x (R*crossRadius r j))
    (h : ∀ k ∈ neighborhood (r.tiles j) ((r.tiles j).label x) (R+3),
      u ∉ m.event i r B c d a hn j k) :
    (m.staged i r B c d a hn j j).U (fun _ => true) u f = 0 := by
  let l := m.staged i r B c d a hn j j
  let p := m.panel i r B c d a hn j j
  let w := Real.sqrt (r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have ht : Screen.Truncated (l.full u) n :=
    ⟨rfl,_,l.measurable,l.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
  have hs : MeasurableSet (testing (R*w) x) := measurableSet_closedBall
  have he : MeasurableSet (testing (R*w+w/2) x) := measurableSet_closedBall
  have hg : Inside (l.Φ f) x (R*w+w/2) := (ht.spread hs he (by
    intro z hz y hy
    have hz' : R*w+w/2 < dist z x := lt_of_not_ge hz
    have hy' : dist y x ≤ R*w := hy
    change w/10 ≤ dist z y
    linarith only [dist_triangle z y x,hz',hy',hw])).vanish f hf
  let g := p.K (fun _ => true) u (l.Φ f)
  have he' : g = 0 := by
    apply Lp.ext
    filter_upwards [hg,p.apply_ae (fun _ => true) u (l.Φ f),
      Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with z hz hu h₀
    change g z = (0:UnitTorusL2) z
    unfold g
    rw [hu,h₀]
    by_cases hh : z ∈ testing (R*w+w/2) x
    · have h₀ : p.m u z = 0 := by
        by_contra ht
        apply h ((r.tiles j).label z) _ (show u ∈ m.event i r B c d a hn j ((r.tiles j).label z)
          from ⟨z,rfl,ht⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        let y := (r.tiles j).center ((r.tiles j).label z)
        let v := (r.tiles j).center ((r.tiles j).label x)
        have h₁ : dist z y ≤ w := (r.tiles j).near z
        have h₂ : dist x v ≤ w := (r.tiles j).near x
        change dist v y < (R+3)*w
        change dist z x ≤ R*w+w/2 at hh
        linarith only [dist_triangle v x y,dist_triangle x z y,dist_comm z x,dist_comm v x,
          hh,h₁,h₂,hw]
      simp [h₀]
    · simp [hz hh]
  change ((l.M/l.t:ℝ):ℂ) • l.Φ.adjoint g = 0
  rw [he',map_zero,smul_zero]

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {p : Course (Space Ω) m} {j : ℕ}

def nearby_event (p : Course (Space Ω) m) (j : ℕ) (x : UnitTorus) (R : ℝ) :=
  ⋃ k ∈ neighborhood (p.r.tiles j) ((p.r.tiles j).label x) (R+3), (p.site j k).event

theorem inactive_difference (ho : p.Origin W φ L B) (j : ℕ) {R : ℝ}
    (x : UnitTorus) (z : Space Ω) (hz : z ∉ nearby_event p j x R) (f : UnitTorusL2)
    (hf : Inside f x (R*crossRadius p.r j)) :
    (p.pre (j+1)).V z f = (p.pre j).V z f := by
  obtain ⟨N,i,c,ξ,G,hG,hn,r,_,_,_,_,_,rfl⟩ := ho
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let y := original W φ i B c d
  let u := m.data W φ i r j z
  have he (k : ℕ) (hk : k ≤ j+1) : (m.startAt i r B c d a hn j k).V u =
      (m.prior W r a hn y k).V z := by
    cases k with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ i r B c d a hn j z k (Nat.le_of_succ_le_succ hk)
        (fun _ => true)
  have hp (k) (hk : k ∈ neighborhood (r.tiles j) ((r.tiles j).label x) (R+3)) :
      u ∉ m.event i r B c d a hn j k := by
    intro h
    have hh : z ∈ m.active W φ i r B c d a hn j k := by rw [m.active_eq]; exact h
    exact hz (mem_iUnion₂.mpr ⟨k,hk,m.alarms W r a hn y j k hh⟩)
  change (m.prior W r a hn y (j+1)).V z f = (m.prior W r a hn y j).V z f
  rw [← he _ le_rfl,← he _ (Nat.le_succ j)]
  let l := m.staged i r B c d a hn j j
  change l.start.V u f + l.U (fun _ => true) u f = l.start.V u f
  exact add_eq_left.mpr (inactive i m r B c d a hn j u x f hf hp)

theorem near_price (ho : v.p.Origin W φ L B) (hj : j < v.j) {R : ℝ}
    (hr : 0 < R) (x : UnitTorus) :
    (supply P).real (nearby_event v.p j x R) ≤
      (2*(R+3)+1)^4*Real.exp (-(β/2)*v.p.i.length) := by
  let w := crossRadius v.p.r j
  have hw : 0 < w := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hu : w ≤ 1 := Real.sqrt_le_one.mpr (v.p.r.unit _ (hj.trans v.inside))
  let t := v.p.r.tiles j
  let J := neighborhood t (t.label x) (R+3)
  have h (k) (_ : k ∈ J) : (supply P).real (v.p.site j k).event ≤
      Real.exp (-(β/2)*v.p.i.length) :=
    (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (v.prior_cost ho.regular j hj k)).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  refine (measureReal_biUnion_finset_le J (fun k => (v.p.site j k).event)).trans
    ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (nearby t _ hw hu (by positivity)) (Real.exp_nonneg _)

end Critical.Shield.Alarm.OffBall.Source
