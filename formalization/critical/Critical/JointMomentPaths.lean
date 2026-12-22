import Critical.JointMhold
import Critical.JointReset

/-! Passage from the spatial moment estimates on the actual mass
lines to the comparison at two cutoffs. The same polynomial losses
can be used at both radii by increasing the exponent. -/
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

def MomentStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ C r σ b t : ℝ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)
  let α := A/4 * scale j ^ (-ρ)
  let V := Seed.copy W 0
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.MomentCross φ W d B s m mesh align p z (j+1) j α A (scale j) σ b t ∧
    q.MomentCross φ W d B s m mesh align p z (j+1) (j+1) α A (scale j) σ b t) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let f := q.point j (z j)
    let x := align j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { f with c := x, mass := hm }
      RealAxis.Resets φ V ((q.point j (p j)).law φ V) (a.law φ V) (scale j) C r ∧
      q.MomentCross φ W d B s m mesh align p z j j α A (scale j) σ b t)

structure MomentPaths : Prop where
  single : q.SinglePath u
  pair : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ A δ ρ κ C r b w : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧
      20*r ≤ 1 ∧ 0 < b ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.MomentStep φ W d B s m mesh align p z j A δ ρ κ C r σ b w

variable {q φ W u d B s m mesh align}

theorem MomentPaths.resets (h : q.MomentPaths φ W u d B s m mesh align) :
    q.ResetPaths φ W u d B s m mesh align := by
  obtain ⟨σ,hσ,hp⟩ := h.pair
  refine ⟨h.single,σ,hσ,?_⟩
  intro R hR
  obtain ⟨A,δ,ρ,κ,C,r,b,w,hA,hδ,hρ,hκ,hC,hr,hs,hb,hh⟩ := hp R hR
  refine ⟨A,δ,ρ,κ,C,r,hA,hδ,hρ,hκ,hC,hr,hs,?_⟩
  filter_upwards [hh,q.mhold_of_moments φ W d B s m mesh align hA hb ρ σ w] with j hj ht
  filter_upwards [hj] with t hp'
  intro a a' ha ha'
  obtain ⟨h₁,h₂,h₃⟩ := hp' a a' ha ha'
  refine ⟨h₁,fun h => ?_,fun h => ?_⟩
  · obtain ⟨hm,hx,hy⟩ := h₂ h
    exact ⟨hm,ht _ _ (j+1) j (Nat.le_succ _) le_rfl hm hx,
      ht _ _ (j+1) (j+1) le_rfl le_rfl hm hy⟩
  · obtain ⟨hm,he,hd⟩ := h₃ h
    exact ⟨hm,he,ht _ _ j j le_rfl (Nat.le_succ _) hm hd⟩

theorem MomentPaths.paths (h : q.MomentPaths φ W u d B s m mesh align) (hB : 0 < B)
    (norms : Collar.normalized m) :
    q.JointPaths φ (Seed.copy W 0) u (q.physicalDirections φ W d B s m mesh align) :=
  h.resets.transport.paths hB norms

end Critical.Trajectory.Chart
