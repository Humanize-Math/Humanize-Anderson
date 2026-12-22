import Critical.ChartControl
import Critical.ChartEntries

/-! Compare the actual ten entries and determinant clock of the
recorded parameters. In the small-coordinate regime the second
measurement is fixed, and only the mass of its aligned copy varies. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Lifts
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

/-- The extra point has the second strength, cutoff and matrix.
The replacement mass stays in the chart's corridor. -/
def Align (j : ℕ) (p z : Record.Box) (α e v : ℝ) : Prop :=
  let b := q.point j z
  ∃ (m : ℝ) (hm : |m| ≤ q.L * Real.exp (2*scale j)),
    let r : Record.Point (scale j) q.L := { b with c := m, mass := hm }
    RealAxis.PhysicalMesh φ W ((q.point j p).law φ W) (r.law φ W) (e/2) ∧
    Reading α (e/2) (scale j ^ (1/4:ℝ)*(b.c-m)) v

section
variable {q φ W}
theorem Align.alignment {j : ℕ} {p z : Record.Box} {α e v : ℝ} (h : Align q φ W j p z α e v) :
    Alignment φ W (scale j) α e v ((q.point j p).law φ W) ((q.point j z).law φ W) := by
  obtain ⟨m,hm,hl,hr⟩ := h
  exact ⟨q.L,{ q.point j z with c := m, mass := hm },q.point j z,rfl,rfl,hl.mesh,rfl,hr⟩
end

/-- Two-loop and matrix estimates are taken on the actual records,
including the unscaled physical cutoff on the final step. -/
def Propagation (C η : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  (∀ l, j ≤ l → l < i.last → q.ClockStep i x l (C * scale l ^ (-η))) ∧
  (∀ l, j ≤ l → l < i.last →
    MatrixStep (q.matrixAt i x l) (q.matrixAt i x (l+1)) (C / lengthAt i (l+1)))

def Pairs : Prop :=
  ∀ (i i' : ℕ → Cutoff) (a a' : ℕ → ℝ) (m m' : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto i' atTop (Cutoff.approach u) →
    Tendsto a atTop (𝓝 m) → Tendsto a' atTop (𝓝 m') →
    ∃ C η ρ κ c : ℝ, 0 < C ∧ 12*GaussianShift.peak ≤ C ∧
      0 < η ∧ η ≤ 1 / 2 ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let d := q.model φ W
      let S := scheme d φ W u
      let p := S.data (i n) (a n)
      let z := S.data (i' n) (a' n)
      let Y := Record.Box.records.coordinates.Y p z
      let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)
      let v := S.delta p z
      let α := C/4 * scale j ^ (-ρ)
      let e := Real.exp (-2*c*scale j)
      q.Propagation C η (i n) (parameter d (i n) (a n)) j ∧
      q.Propagation C η (i' n) (parameter d (i' n) (a' n)) j ∧
      Secant.Rectangle (scale j) (C * scale j ^ (-η) / 2)
        (C * Real.exp (-4*κ*scale j)/8) (Y j) (Y (j+1)) (G j) (G (j+1)) ∧
      (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
        Interface α e (v j) (v (j+1))) ∧
      (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
        q.Align φ W j (p j) (z j) α e (v j))

variable {q φ W u}

theorem Pairs.aligned (h : q.Pairs φ W u) : Aligned φ W (q.model φ W) u := by
  refine ⟨Record.Box.records,?_⟩
  intro i i' a a' m m' hi hi' ha ha'
  obtain ⟨C,η,ρ,κ,c,hC,hscale,hη,hs,hρ,hκ,hc,h⟩ := h i i' a a' m m' hi hi' ha ha'
  refine ⟨C,η,ρ,κ,c,hC,hscale,hη,hs,hρ,hκ,hc,?_⟩
  filter_upwards [h,scale_tendsto.eventually (eventually_ge_atTop (16:ℝ))] with j hj h₀
  filter_upwards [hj,((q.model φ W).diverges.comp hi).eventually (eventually_gt_atTop j),
    ((q.model φ W).diverges.comp hi').eventually (eventually_gt_atTop j)] with n hn h₁ h₂
  obtain ⟨hp,hq,hl,hr,ht⟩ := hn
  exact ⟨(Leg.of_entries h₁ h₀ hp.1 hp.2).trace,(Leg.of_entries h₂ h₀ hq.1 hq.2).trace,
    hl,hr,fun h => (ht h).alignment⟩

end Critical.Trajectory.Chart
