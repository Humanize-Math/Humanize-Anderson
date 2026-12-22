import Critical.RecordChart
import Critical.ChartStay
import Critical.ResetBudget
import Critical.Uniform

/-! Compact records and genuine real-axis comparisons at every
successive pair of scales, including the terminal partial interval. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

def vertex (i : Cutoff) (x : ℝ) (j : ℕ) :=
  if j < i.last then (q.point j (q.record i x j)).law φ W else physicalLaw φ W i x

theorem vertex_eq (i : Cutoff) (x : ℝ) (j : ℕ) :
    lawHomeo (lawAt (q.model φ W) φ W i x j) =
      q.vertex φ W i (parameter (q.model φ W) i x) j := by
  rw [lawAt,Homeomorph.apply_symm_apply]
  rfl

structure Path : Prop where
  rate : 0 < q.rate
  small : 20*q.rate ≤ 1
  massRate : 0 < q.massRate
  power : 0 < q.η
  shooting : ∃ b : MassBox φ, ∀ᶠ i in Cutoff.approach u,
    b.Initial i → (q.plan i).Motion b W i
  lift : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (q.plan i).Safe (q.plan i).base →
      ∀ a : ℝ, |a| ≤ R →
        let d := q.model φ W
        let x := parameter d i a
        q.valid i x i.last ∧ ∀ l, j ≤ l → l < i.last →
          q.valid i x (l+1) → |V d i a (l+1)| ≤ 2*R+1 →
          q.valid i x l ∧ Step d C i a l ∧
            RealAxis.Resets φ W (q.vertex φ W i x l) (q.vertex φ W i x (l+1))
              (scale l) C q.rate

variable {q φ W u}

theorem Path.control (h : q.Path φ W u) : Control (q.model φ W) φ W u := by
  refine ⟨h.rate,h.massRate,h.power,h.shooting,q.continuous φ W,q.coordinate φ W,?_⟩
  intro R hR
  obtain ⟨C,hC,hj⟩ := h.lift R hR
  refine ⟨C,hC,?_⟩
  obtain ⟨k,hres⟩ := eventually_atTop.1 (scale_tendsto.eventually
    (RealAxis.eventual_resets (φ := φ) (W := W) h.rate h.small hC))
  filter_upwards [hj,eventually_ge_atTop k] with j h₁ hjk
  filter_upwards [h₁] with i h₂
  intro hs a ha
  obtain ⟨ht,hstep⟩ := h₂ hs a ha
  refine ⟨ht,?_⟩
  intro l hl hk hv hw
  obtain ⟨hv',hs',hm⟩ := hstep l hl hk hv hw
  refine ⟨hv',hs',?_⟩
  rw [vertex_eq,vertex_eq]
  exact (hres l (hjk.trans hl) hm).mesh

/-- Only insertion layers have to be constructed at the recorded
points. Their law and the parameter bounds are fixed by the chart. -/
structure Screening (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ β : ℝ) where
  path : q.Path φ W u
  tests : q.ResidualStays φ W u
  speed : ρ ≤ q.rate
  C : ℝ
  large : 160000 ≤ C
  terminal : ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Nonempty (TerminalSpectrum.Layers φ W i (parameter (q.model φ W) i b) (scale i.last) C β)
  recorded : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ W) i b
      q.valid i x k → Nonempty ((q.point k (q.record i x k)).Layers φ W C β)

def Screening.regime {ρ β : ℝ} (h : q.Screening φ W u ρ β) :
    Regime φ W u Record.Box ρ β where
  model := q.model φ W
  control := h.path.control
  tests := h.tests.physical
  speed := h.speed
  C := h.C
  large := h.large
  terminal := h.terminal
  recorded R hR := by
    refine ⟨q.L,?_⟩
    filter_upwards [h.recorded R hR] with j hj
    filter_upwards [hj] with i hi
    intro b hb k hk hv
    exact ⟨q.point k (q.record i (parameter (q.model φ W) i b) k),rfl,hi b hb k hk hv⟩

end Critical.Trajectory.Chart
