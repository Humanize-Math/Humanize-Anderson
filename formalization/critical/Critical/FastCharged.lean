import Critical.FastCurveGauge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastChargedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Both rows use the same normalization N, even if the second
physical cutoff was generated starting from length 2N. -/
def readings (s : Gauge W φ m B M) (N : ℝ) (x : State) (a : Coordinates.Kinetic) : Fast :=
  Meter.reading (Seed.product P : Measure (ℕ → Ω)) N s.acquisition (s.finalPhase x) a

def Charged (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (K N δ D ξ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      Meter.Costs (Seed.product P : Measure (ℕ → Ω)) (v.pathPhase p z c (count N) i) v.acquisition a
        (GridLine.part (count N) • Secant.normalize N (firstChange j p z) (secondChange p z))
        (GridLine.part (count N) * Secant.weight N (firstChange j p z) (secondChange p z)) K N δ D ξ

theorem Charged.measured (h : v.Charged R T p z K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hn : 0 < N) (hs : 1/Real.sqrt (scale j) ≤ β/1024) :
    v.Measured R T p z (v.readings N) K N δ D₀ ξ := by
  intro c hc hd i hi a hm
  obtain ⟨_,_,_,hr⟩ := v.path_regular e w hT hs hc (fun t ht => (hd t ht).1) hi
  exact ((h c hc hd i hi hm).orbit hr).actual hn

structure PhysicalCosts (v : Gauge W φ m B (scale j)) (v' : Gauge W φ m.half B (scale (j+1)))
    (R T : ℝ) (p z p' z' : Record.Box) (K δ κ D ξ : ℝ) : Prop where
  lower : v.Charged R T p z K (scale j) δ D ξ
  upper : v'.Charged R T p' z' K (scale j) δ D ξ
  first : Carried v v' R T p p' (project (scale j) (v.readings (scale j)))
    (project (scale j) (v'.readings (scale j))) K κ
  second : Carried v v' R T z z' (project (scale j) (v.readings (scale j)))
    (project (scale j) (v'.readings (scale j))) K κ

theorem PhysicalCosts.samples (h : PhysicalCosts v v' R T p z p' z' K δ κ D₀ ξ)
    (e : Ends β M₀ j p z) (e' : Ends (β/2) M₀ (j+1) p' z')
    (w : Window M₀ T (scale j)) (w' : Window M₀ T (scale (j+1)))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ (β/2)/1024) :
    Samples v v' R T p z p' z' (v.readings (scale j)) (v'.readings (scale j)) K δ κ D₀ ξ := by
  have hm := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (scale_pos j))
    (Real.sqrt_le_sqrt (scale_mono (Nat.le_succ j)))
  exact ⟨h.lower.measured e w hT (scale_pos j) (hs.trans (by linarith only [q.beta])),
    h.upper.measured e' w' hT (scale_pos j) (hm.trans hs),h.first,h.second⟩

end Gauge
end Critical.Shield.Method.Vary

