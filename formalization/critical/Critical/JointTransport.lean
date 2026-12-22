import Critical.JointCross
import Critical.JointMeasurements

/-! Two terminal cutoffs. The mass data use unscaled means on all
three physical intervals. The small matrix, geometric and spectral
conditions follow from the single trajectory and the fixed mesh. -/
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

def TransportStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ c σ : ℝ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)
  let α := A/4 * scale j ^ (-ρ)
  let e := Real.exp (-2*c*scale j)
  let V := Seed.copy W 0
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.Mhold φ W d B s m mesh align p z (j+1) j α A (scale j) σ ∧
    q.Mhold φ W d B s m mesh align p z (j+1) (j+1) α A (scale j) σ) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let r := q.point j (z j)
    let x := align j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { r with c := x, mass := hm }
      RealAxis.PhysicalMesh φ V ((q.point j (p j)).law φ V) (a.law φ V) (e/2) ∧
      q.Mhold φ W d B s m mesh align p z j j α A (scale j) σ)

structure Transport : Prop where
  single : q.SinglePath u
  pair : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ A δ ρ κ c : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧ c ≤ σ ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.TransportStep φ W d B s m mesh align p z j A δ ρ κ c σ

variable {q φ W u d B s m mesh align}

theorem TransportStep.lift {p z : ℕ → Record.Box} {j : ℕ} {A δ ρ κ c σ : ℝ}
    (h : q.TransportStep φ W d B s m mesh align p z j A δ ρ κ c σ)
    (hc : q.Crossing φ W d B s m mesh align j σ) (hA : 1 ≤ A)
    (h₁ : matrixCube (z j).matrix ((10*s.δ)/256))
    (h₂ : matrixCube (z (j+1)).matrix ((10*s.δ)/256)) :
    q.HeldPairStep φ (Seed.copy W 0) (q.physicalDirections φ W d B s m mesh align)
      p z j A δ ρ κ c σ := by
  obtain ⟨hr,hu,hl⟩ := h
  refine ⟨hr,fun hh => ?_,fun hh => ?_⟩
  · obtain ⟨hm,hx,hy⟩ := hu hh
    exact ⟨hm,hc p z (j+1) j le_rfl (Nat.le_succ _) le_rfl h₂ A _ hA hx,
      hc p z (j+1) (j+1) (Nat.le_succ _) le_rfl le_rfl h₂ A _ hA hy⟩
  · obtain ⟨hm,hmesh,hd⟩ := hl hh
    exact ⟨hm,hmesh,hc p z j j le_rfl le_rfl (Nat.le_succ _) h₁ A _ hA hd⟩

theorem Transport.paths (h : q.Transport φ W u d B s m mesh align) (hB : 0 < B)
    (norms : Collar.normalized m) :
    q.JointPaths φ (Seed.copy W 0) u (q.physicalDirections φ W d B s m mesh align) := by
  obtain ⟨σ,hσ,hp⟩ := h.pair
  refine ⟨h.single,σ,hσ,?_⟩
  intro R hR
  obtain ⟨A,δ,ρ,κ,c,hA,hδ,hρ,hκ,hc,hs,hh⟩ := hp R hR
  refine ⟨A,δ,ρ,κ,c,hA,hδ,hρ,hκ,hc,hs,?_⟩
  have hd : 0 < 10*s.δ/256 := by have := s.pos; positivity
  have ht : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  filter_upwards [hh,h.single.near hR hd,q.crossing φ W d B s m mesh align hB norms hσ]
    with j hj hn ht'
  have he := ((q.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  filter_upwards [hj,ht.eventually hn,ht.eventually he] with t hp' hn' he'
  intro a a' ha ha'
  change j+1 < t.2.last at he'
  exact (hp' a a' ha ha').lift ht' hA
    (hn' _ ha' j (Finset.mem_Ico.mpr ⟨le_rfl,lt_trans (Nat.lt_succ_self _) he'⟩))
    (hn' _ ha' (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,he'⟩))

theorem jointMeasurements_of_transport
    (h : ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
      (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ),
        q.Alarms φ W u B s m ∧ q.Transport φ W u d B s m mesh align) :
    q.JointMeasurements φ W u d := by
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro B ⟨⟨s,m,mesh,align,ha,ht⟩,hB⟩
  exact ⟨s,m,mesh,align,ha,ht.paths hB ha.basis.normalized⟩

end Critical.Trajectory.Chart
