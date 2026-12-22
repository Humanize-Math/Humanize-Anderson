import Critical.JointClusterCross
import Critical.JointRowPaths

/-! A sufficient condition for the two-path estimates involving
the physical samples, spatial power and activation events, and
the second moment with the original measurement matrix. -/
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

def ClusterStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ C r σ t : ℝ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)

  let V := Seed.copy W 0
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.ClusterCross φ W d B s m mesh align p z (j+1) j ρ A (scale j) σ t ∧
    q.ClusterCross φ W d B s m mesh align p z (j+1) (j+1) ρ A (scale j) σ t) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let f := q.point j (z j)
    let x := align j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { f with c := x, mass := hm }
      RealAxis.Resets φ V ((q.point j (p j)).law φ V) (a.law φ V) (scale j) C r ∧
      q.ClusterCross φ W d B s m mesh align p z j j ρ A (scale j) σ t)

structure ClusterPaths : Prop where
  single : q.SinglePath u
  pair : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ A δ ρ κ C r w : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧
      20*r ≤ 1 ∧ 0 ≤ w ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.ClusterStep φ W d B s m mesh align p z j A δ ρ κ C r σ w

variable {q φ W u d B s m mesh align}

theorem ClusterPaths.rows (h : q.ClusterPaths φ W u d B s m mesh align)
    (hB : 0 < B) (norms : Collar.normalized m) :
    q.RowPaths φ W u d B s m mesh align := by
  obtain ⟨σ,hσ,hp⟩ := h.pair
  refine ⟨h.single,σ,hσ,?_⟩
  intro R hR
  obtain ⟨A,δ,ρ,κ,C,r,w,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw,hh⟩ := hp R hR
  refine ⟨A,δ,ρ,κ,C,r,w,hA,hδ,hρ,hκ,hC,hr,hs,hw,?_⟩
  have hd : 0 < 10*s.δ/256 := by have := s.pos; positivity
  have ht : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  obtain ⟨D,_,hD,_,hprop⟩ := h.single.propagate hR
  filter_upwards [hh,h.single.near hR hd,hprop,
    q.cluster_reduction φ W d B s m mesh align hB norms hD hρ'] with j hj hn hd' hrow
  have he := ((q.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  filter_upwards [hj,ht.eventually hn,ht.eventually hd',ht.eventually he]
    with t hp' hn' hd'' he'
  intro a a' ha ha'
  change j+1 < t.2.last at he'
  have h₀ : j ∈ Finset.Ico j t.2.last :=
    Finset.mem_Ico.mpr ⟨le_rfl,lt_trans (Nat.lt_succ_self _) he'⟩
  have h₁ : j+1 ∈ Finset.Ico j t.2.last :=
    Finset.mem_Ico.mpr ⟨Nat.le_succ _,he'⟩
  have hm₀ := (hd'' _ ha').matrix_bound hD le_rfl (lt_trans (Nat.lt_succ_self _) he')
  have hm₁ := (hd'' _ ha').matrix_bound hD (Nat.le_succ _) he'
  obtain ⟨hy,h₂,h₃⟩ := hp' a a' ha ha'
  refine ⟨hy,fun h => ?_,fun h => ?_⟩
  · obtain ⟨hm,hx,hz⟩ := h₂ h
    exact ⟨hm,hrow _ _ (j+1) j le_rfl (Nat.le_succ _) le_rfl
      (hn' _ ha' _ h₁) hm₁ hm _ _ _ hA hw hx,
      hrow _ _ (j+1) (j+1) (Nat.le_succ _) le_rfl le_rfl
      (hn' _ ha' _ h₁) hm₁ hm _ _ _ hA hw hz⟩
  · obtain ⟨hm,he,hd⟩ := h₃ h
    exact ⟨hm,he,hrow _ _ j j le_rfl le_rfl (Nat.le_succ _)
      (hn' _ ha' _ h₀) hm₀ hm _ _ _ hA hw hd⟩

theorem ClusterPaths.paths (h : q.ClusterPaths φ W u d B s m mesh align) (hB : 0 < B)
    (norms : Collar.normalized m) :
    q.JointPaths φ (Seed.copy W 0) u (q.physicalDirections φ W d B s m mesh align) :=
  (h.rows hB norms).paths hB norms

end Critical.Trajectory.Chart
