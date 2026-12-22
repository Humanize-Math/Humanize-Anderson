import Critical.JointPackedCross
import Critical.JointScopedPaths

/-! No dyadic origin is required for the initial comparison.
The estimates apply in particular at the physical cutoff. -/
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

variable (scope : Alarm.Course (Space Ω) m → Prop)

def PackedStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ C r σ t : ℝ) (J f : ℕ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)

  let V := Seed.copy W 0
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.PackedCross φ W d B s m mesh scope align p z (j+1) j ρ A (scale j) σ t J f ∧
    q.PackedCross φ W d B s m mesh scope align p z (j+1) (j+1) ρ A (scale j) σ t J f) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let base := q.point j (z j)
    let x := align j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { base with c := x, mass := hm }
      RealAxis.Resets φ V ((q.point j (p j)).law φ V) (a.law φ V) (scale j) C r ∧
      q.PackedCross φ W d B s m mesh scope align p z j j ρ A (scale j) σ t J f)

theorem packed_mass {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
    (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
    (hn : 0 < (⌊p.i.length⌋₊:ℝ)) {x ρ S a : ℝ} {J f : ℕ}
    (hu : q.Recovery φ W d B s m scope J f (scale j))
    (hs : 0 < S) (hs' : S ≤ scale j) (ht : 1 ≤ N)
    (h : q.PackedMass φ W d B s m mesh p j hr hn scope x ρ S a J f) :
    q.ScopedMass φ W d B s m mesh p j hr hn scope x ρ S a J := by
  have he : 1 ≤ p.i.length := ht.trans p.size.length.ge
  have hp := p.i.length_pos
  refine ⟨spread p.i J f,p.i.length^f,one_le_pow₀ (one_le_pow₀ he),by positivity,?_,h.2⟩
  intro c hc
  obtain ⟨hx,hy,hz⟩ := h.1 c hc
  exact ⟨hx,hy,hu _ _ _ _ _ _ hx hz S hs hs'⟩

theorem packed_step (hB : 0 < B) (prof : m.Profiles)
    (origin : ∀ v, scope v → v.Origin W φ (q.L+1) B)
    (trust : ∃ T : ℝ, ∀ v, scope v → T ≤ v.i.length →
      ∀ j < v.r.k, v.trusted (supply P) j) (J f : ℕ) :
    ∀ᶠ j in atTop, ∀ {p z : ℕ → Record.Box} {A δ ρ κ C r σ t : ℝ},
      q.PackedStep φ W d B s m mesh align scope p z j A δ ρ κ C r σ t J f →
      q.ScopedStep φ W d B s m mesh align scope p z j A δ ρ κ C r σ t J := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (q.recovery φ W d B s m scope hB prof origin trust J f)
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with j htop hs
  have hpos := zero_lt_one.trans_le hs
  have hm := scale_mono (Nat.le_succ j)
  have hu := ht _ htop
  have hv := ht _ (htop.trans hm)
  intro p z A δ ρ κ C r σ t h
  refine ⟨h.1,fun hb => ?_,fun hb => ?_⟩
  · obtain ⟨hmass,hx,hz⟩ := h.2.1 hb
    exact ⟨hmass,q.packed_cross φ W d B s m mesh scope align _ _ (j+1) j
      hu hpos le_rfl (hs.trans hm) hx,
      q.packed_cross φ W d B s m mesh scope align _ _ (j+1) (j+1)
        hv hpos hm (hs.trans hm) hz⟩
  · obtain ⟨hmass,he,hd⟩ := h.2.2 hb
    exact ⟨hmass,he,q.packed_cross φ W d B s m mesh scope align _ _ j j hu hpos le_rfl hs hd⟩

end Critical.Trajectory.Chart

