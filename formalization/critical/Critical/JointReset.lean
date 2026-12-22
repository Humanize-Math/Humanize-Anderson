import Critical.JointTransport

/-! The two-law comparison at a common cutoff uses the same reset
estimates as the individual trajectory. Its rate can depend on the
bounded window of terminal mass displacements. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

theorem RealAxis.resets_mesh {r C c : ℝ} (hr : 0 < r) (hs : 20*r ≤ 1) (hC : 0 < C)
    (hc : 2*c < r) : ∀ᶠ j in atTop, ∀ {μ ν : Law},
    RealAxis.Resets φ W μ ν (scale j) C r →
    RealAxis.PhysicalMesh φ W μ ν (Real.exp (-2*c*scale j)/2) := by
  have hl := (scale_exp_tendsto (sub_pos.mpr hc)).const_mul C
  rw [mul_zero] at hl
  filter_upwards [scale_tendsto.eventually
    (RealAxis.eventual_resets (φ := φ) (W := W) hr hs hC),
    hl.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j hj ht
  intro μ ν hm
  obtain ⟨n,p,e,h₀,h₁,he,hu⟩ := hj hm
  refine ⟨n,p,e,h₀,h₁,he,hu.trans ?_⟩
  rw [show -r*scale j = -(r-2*c)*scale j + -2*c*scale j by ring,Real.exp_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq (by ring)

namespace Trajectory.Chart
variable (q : Chart) (φ W) (u : ℝ) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)

def ResetStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ C r σ : ℝ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)
  let α := A/4 * scale j ^ (-ρ)
  let V := Seed.copy W 0
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.Mhold φ W d B s m mesh align p z (j+1) j α A (scale j) σ ∧
    q.Mhold φ W d B s m mesh align p z (j+1) (j+1) α A (scale j) σ) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let b := q.point j (z j)
    let x := align j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { b with c := x, mass := hm }
      RealAxis.Resets φ V ((q.point j (p j)).law φ V) (a.law φ V) (scale j) C r ∧
      q.Mhold φ W d B s m mesh align p z j j α A (scale j) σ)

structure ResetPaths : Prop where
  single : q.SinglePath u
  pair : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ A δ ρ κ C r : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧ 20*r ≤ 1 ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.ResetStep φ W d B s m mesh align p z j A δ ρ κ C r σ

variable {q φ W u d B s m mesh align}

theorem ResetPaths.transport (h : q.ResetPaths φ W u d B s m mesh align) :
    q.Transport φ W u d B s m mesh align := by
  obtain ⟨σ,hσ,hp⟩ := h.pair
  refine ⟨h.single,σ,hσ,?_⟩
  intro R hR
  obtain ⟨A,δ,ρ,κ,C,r,hA,hδ,hρ,hκ,hC,hr,hs,hh⟩ := hp R hR
  let c := min σ (r/4)
  have hc : 2*c < r := by
    linarith only [hr,show c ≤ r/4 from min_le_right _ _]
  refine ⟨A,δ,ρ,κ,c,hA,hδ,hρ,hκ,lt_min hσ (by positivity),min_le_left _ _,?_⟩
  filter_upwards [hh,RealAxis.resets_mesh (φ := φ) (W := Seed.copy W 0) hr hs hC hc] with j hj ht
  filter_upwards [hj] with t hp'
  intro a a' ha ha'
  obtain ⟨h₁,h₂,h₃⟩ := hp' a a' ha ha'
  refine ⟨h₁,h₂,fun h => ?_⟩
  obtain ⟨hm,he,hd⟩ := h₃ h
  exact ⟨hm,ht he,hd⟩

end Trajectory.Chart
end Critical
