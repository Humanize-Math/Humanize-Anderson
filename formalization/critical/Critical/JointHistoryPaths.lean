import Critical.JointClusterPaths
import Critical.JointHistoryCross

/-! The two-path hypothesis in terms of estimates on one physical
history at a time. Full inverses suffice in all spatial power bounds. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)

def HistoryStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ C r σ t : ℝ) (J : ℕ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)

  let V := Seed.copy W 0
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.HistoryCross φ W d B s m mesh align p z (j+1) j ρ A (scale j) σ t J ∧
    q.HistoryCross φ W d B s m mesh align p z (j+1) (j+1) ρ A (scale j) σ t J) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let f := q.point j (z j)
    let x := align j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { f with c := x, mass := hm }
      RealAxis.Resets φ V ((q.point j (p j)).law φ V) (a.law φ V) (scale j) C r ∧
      q.HistoryCross φ W d B s m mesh align p z j j ρ A (scale j) σ t J)

structure HistoryPaths : Prop where
  single : q.SinglePath u
  pair : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ (A δ ρ κ C r w : ℝ) (J : ℕ), 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧
      20*r ≤ 1 ∧ Ladder.price (2*J) ≤ w ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.HistoryStep φ W d B s m mesh align p z j A δ ρ κ C r σ w J

variable {q φ W u d B s m mesh align}

theorem HistoryPaths.clusters (h : q.HistoryPaths φ W u d B s m mesh align)
    (hB : 0 < B) (profiles : m.Profiles) :
    q.ClusterPaths φ W u d B s m mesh align := by
  obtain ⟨σ,hσ,hp⟩ := h.pair
  refine ⟨h.single,σ,hσ,?_⟩
  intro R hR
  obtain ⟨A,δ,ρ,κ,C,r,w,J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw,hh⟩ := hp R hR
  have hw' : 0 ≤ w := le_trans (by unfold Ladder.price; positivity) hw
  refine ⟨A,δ,ρ,κ,C,r,w,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw',?_⟩
  have hd : 0 < 10*s.δ/256 := by have := s.pos; positivity
  have ht : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  obtain ⟨T,hT⟩ := eventually_atTop.mp (m.compressed W φ profiles (2*J))
  filter_upwards [hh,h.single.near hR hd,scale_tendsto.eventually (eventually_ge_atTop T)]
    with j hj hn htop
  have he := ((q.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  filter_upwards [hj,ht.eventually hn,ht.eventually he] with t hp' hn' he'
  intro a a' ha ha'
  change j+1 < t.2.last at he'
  have h₀ : j ∈ Finset.Ico j t.2.last :=
    Finset.mem_Ico.mpr ⟨le_rfl,lt_trans (Nat.lt_succ_self _) he'⟩
  have h₁ : j+1 ∈ Finset.Ico j t.2.last :=
    Finset.mem_Ico.mpr ⟨Nat.le_succ _,he'⟩
  have hc := @hT _ htop
  have hu := scale_mono (Nat.le_succ j)
  have hc' := @hT _ (htop.trans hu)
  obtain ⟨hy,h₂,h₃⟩ := hp' a a' ha ha'
  refine ⟨hy,fun h => ?_,fun h => ?_⟩
  · obtain ⟨hm,hx,hz⟩ := h₂ h
    exact ⟨hm,q.cluster_cross φ W d B s m mesh align _ _ (j+1) j hc hB (scale_pos j)
      le_rfl (Nat.le_succ _) (hn' _ ha' _ h₁) hm hw hx,
      q.cluster_cross φ W d B s m mesh align _ _ (j+1) (j+1) hc' hB (scale_pos j)
        hu le_rfl (hn' _ ha' _ h₁) hm hw hz⟩
  · obtain ⟨hm,he,hd⟩ := h₃ h
    exact ⟨hm,he,q.cluster_cross φ W d B s m mesh align _ _ j j hc hB (scale_pos j)
      le_rfl le_rfl (hn' _ ha' _ h₀) hm hw hd⟩

theorem HistoryPaths.rows (h : q.HistoryPaths φ W u d B s m mesh align)
    (hB : 0 < B) (profiles : m.Profiles) (norms : Collar.normalized m) :
    q.RowPaths φ W u d B s m mesh align :=
  (h.clusters hB profiles).rows hB norms

end Critical.Trajectory.Chart

