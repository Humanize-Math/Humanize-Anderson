import Critical.FastPhysicalTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastTableApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

/-- The gateau derivatives in these tests are extracted from the physical path on
the same realization of the noise, simultaneously at every point of the mesh. -/
def LocalChecks (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (K N δ D ξ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        let b := v.physicalTable p z c (count N) i r
        let Z := Meter.arcWeight N j p z (count N)
        let L := Z⁻¹ • (GridLine.part (count N) • N • secondChange p z)
        (∀ l ≤ b.n, ∀ᵐ x ∂(Seed.product P : Measure (ℕ → Ω)),
          HasDerivAt (fun u => Meter.reaction ((v.physicalTable p z c (count N) i u).d l)
            (v.grid.t l) a x) (b.P l x) r) →
        Meter.Cumulants (Seed.product P : Measure (ℕ → Ω)) D N Z ξ
          (b.t b.n) a (b.d b.n) (b.P b.n) ∧
        (0 < Z → Nonempty (Meter.Table.Checks b (Seed.product P : Measure (ℕ → Ω)) a L
          (Meter.bare N j p z (count N) i r) (deriv (Meter.bare N j p z (count N) i) r)
          Z (K/2) N (N^(-δ))))

theorem LocalChecks.charged (h : v.LocalChecks R T p z K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hn : 0 < N) (hs : 1/Real.sqrt (scale j) ≤ β/1024) :
    v.Charged R T p z K N δ D₀ ξ := by
  intro c hc hd i hi a hm
  obtain ⟨_,_,_,hr⟩ := v.path_regular e w hT hs hc (fun t ht => (hd t ht).1) hi
  have hb : β ≤ 1 := by linarith only [q.short]
  refine Meter.ProjectedArc.costs (j := j) (l := p) (y := z) (i := i) (k := count N)
    ?_ hr hn e w hb hi
  filter_upwards [h c hc hd i hi hm, v.table_derivatives e w hT hs hc
    (fun t ht => (hd t ht).1) hi] with r h' hg hu
  obtain ⟨h₁,h₂⟩ := h' hu (hg hu)
  exact ⟨h₁,fun hw => (h₂ hw).some.linearized
    (v.table_valid e w hT hs hc (fun t ht => (hd t ht).1) hi hu) hn hw⟩

end Gauge
end Critical.Shield.Method.Vary

