import Critical.AlarmMassSparse
import Critical.AlarmTail

/-! A cell charge at an insertion sees only active labels within
distance four. This statement concerns the actual truncated heat
operator, including its adjoint. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 820000

private theorem dual_spread {Φ : UnitTorusOperator} {y : UnitTorus} {R D : ℝ}
    (h : Screen.Spread Φ (testing D y)ᶜ (testing R y)ᶜ)
    {u : UnitTorusL2} (hu : Inside u y R) : Inside (Φ.adjoint u) y D := by
  let S := (testing D y)ᶜ
  let v := Φ.adjoint u
  let f := restrictedTorusL2 S measurableSet_closedBall.compl v
  have hf : ⇑f =ᵐ[(volume : Measure UnitTorus)] S.indicator v :=
    by unfold f; exact MemLp.coeFn_toLp _
  have hh : ⟪f,f⟫_ℂ = ⟪f,v⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf] with z hz
    by_cases h : z ∈ S <;> simp [hz,h]
  have hi := h.vanish f (by
    filter_upwards [hf] with z hz h'
    rw [hz,indicator_of_not_mem h'])
  have ht : f = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ),hh,ContinuousLinearMap.adjoint_inner_right,
      MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hu,hi] with z hz hz'
    by_cases h : z ∈ testing R y
    · rw [Pi.zero_apply,hz' (not_not.mpr h),inner_zero_left]
    · rw [Pi.zero_apply,hz h,inner_zero_right]
  rw [ht] at hf
  filter_upwards [hf,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with z hz hz' h'
  rw [indicator_of_mem (show z ∈ S from h')] at hz
  exact hz.symm.trans hz'

variable {β N τ n : ℝ} {s : Setup β}
  (i : Cutoff) (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem insertion_cell (k : Fin (r.tiles j).n) (u : Tape j) (f : UnitTorusL2)
    (hf : Inside f ((r.tiles j).center k) (Real.sqrt (r.t (j+1)))) :
    let l := m.staged i r B c d a hn j j
    let x := (r.tiles j).center k
    let w := Real.sqrt (r.t (j+1))
    Inside (l.U (fun _ => true) u f) x (2*w) ∧
      ((∀ k' ∈ neighborhood (r.tiles j) k 4, u ∉ m.event i r B c d a hn j k') →
        l.U (fun _ => true) u f = 0) := by
  intro l x w
  let p := m.panel i r B c d a hn j j
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have ht : Screen.Truncated (l.full u) n :=
    ⟨rfl,_,l.measurable,l.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
  have hs : MeasurableSet (testing w x) := measurableSet_closedBall
  have he : MeasurableSet (testing (w+w/2) x) := measurableSet_closedBall
  have hh : MeasurableSet (testing (2*w) x) := measurableSet_closedBall
  have hg : Inside (l.Φ f) x (w+w/2) := (ht.spread hs he (by
    intro z hz y hy
    have hz' : w+w/2 < dist z x := lt_of_not_ge hz
    have hy' : dist y x ≤ w := hy
    change w/10 ≤ dist z y
    linarith only [dist_triangle z y x,hz',hy',hw])).vanish f hf
  let g := p.K (fun _ => true) u (l.Φ f)
  have hb : Inside g x (w+w/2) := by
    filter_upwards [hg,p.apply_ae (fun _ => true) u (l.Φ f)] with z hz hu h'
    simp [g,hu,hz h']
  have hv : Inside (l.Φ.adjoint g) x (2*w) := dual_spread
    (ht.spread hh.compl he.compl (by
      intro z hz y hy
      have hz' : dist z x ≤ w+w/2 := not_not.mp hz
      have hy' : 2*w < dist y x := lt_of_not_ge hy
      change w/10 ≤ dist z y
      linarith only [dist_triangle y z x,dist_comm z y,hz',hy',hw])) hb
  refine ⟨hv.smul ((l.M/l.t:ℝ):ℂ),?_⟩
  intro hn'
  have he' : g = 0 := by
    apply Lp.ext
    filter_upwards [hg,p.apply_ae (fun _ => true) u (l.Φ f),
      Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with z hz hu h₀
    change g z = (0:UnitTorusL2) z
    unfold g
    rw [hu,h₀]
    by_cases hh : z ∈ testing (w+w/2) x
    · have h₀ : p.m u z = 0 := by
        by_contra ht
        apply hn' ((r.tiles j).label z) _ (show u ∈ m.event i r B c d a hn j ((r.tiles j).label z)
          from ⟨z,rfl,ht⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        let y := (r.tiles j).center ((r.tiles j).label z)
        have h₁ : dist z y ≤ w := (r.tiles j).near z
        change dist x y < 4*w
        change dist z x ≤ w+w/2 at hh
        linarith only [dist_triangle x z y,dist_comm z x,hh,h₁,hw]
      simp [h₀]
    · simp [hz hh]
  change ((l.M/l.t:ℝ):ℂ) • l.Φ.adjoint g = 0
  rw [he',map_zero,smul_zero]

end Critical.Shield.Alarm.Mass
