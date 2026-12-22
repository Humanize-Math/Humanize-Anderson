import Critical.FastWavePhysical
import Critical.FastWaveStart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastWaveLineInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

def physicalLine (j : ℕ) (p z : Record.Box) (c : ℝ → ℝ) (k i : ℕ) (u : ℝ) : State :=
  curve j p z (segmentAt k i u,c (segmentAt k i u))

def lineSlope (j : ℕ) (p z : Record.Box) (k i : ℕ) :=
  deriv (fun u => couplingAt j p z (segmentAt k i u))

structure Line (s : Gauge W φ m B N) (b : ℝ → State) (r l : ℝ) : Prop where
  domain : ∀ t ∈ Icc (0:ℝ) 1, Inside N (b t)
  lip : ∃ K : ℝ≥0, LipschitzOnWith K (fun t => (b t).2.1) (Icc 0 1)
  smooth : HasDerivAt (fun t => (b t).2.1) l r
  mass : DifferentiableAt ℝ (fun t => (b t).1) r
  clamp : ∀ᵐ z ∂law₀, HasDerivAt (fun u => s.clamp (b u) z) (s.clampMark b r z) r

theorem line_regular (v : Gauge W φ m B (scale j))
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (hT : 0 < T)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r) := by
  let f := physicalLine j p z c k i
  have hb : β ≤ 1 := by linarith only [q.short]
  have h₀ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : Inside (scale j) (f u) :=
    (e.safe w hb hT (lt_add_one T) (_,_) ⟨segment_mem hi hu,
      Ioo_subset_Icc_self (hd _ (segment_mem hi hu))⟩).toInside
  obtain ⟨L,hL⟩ := hc
  obtain ⟨C,hC,h⟩ := e.joint_lip w hb
  have hf : LipschitzOnWith ⟨C,hC⟩ (fun u => (f u).2.1) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu r hr => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (h _ (segment_mem hi hu) _ (segment_mem hi hr) 0).1.trans
      (mul_le_mul_of_nonneg_left (segment_lip (Nat.zero_lt_of_lt hi) _ _ _) hC)
  have hg : LipschitzWith L (fun u => (f u).1) := by
    refine LipschitzWith.of_dist_le_mul fun u r => ?_
    have hl := hL.dist_le_mul (segmentAt k i u) (segmentAt k i r)
    rw [Real.dist_eq,Real.dist_eq] at hl ⊢
    exact hl.trans (mul_le_mul_of_nonneg_left (segment_lip (Nat.zero_lt_of_lt hi) _ _ _) L.2)
  filter_upwards [hg.ae_differentiableAt_real,v.clamp_regularity h₀ ⟨_,hf⟩] with r hr hs hu
  refine ⟨h₀,⟨_,hf⟩,?_,hr,hs hu⟩
  have hh := (e.coupling_smooth w hb (segment_mem hi (Ioo_subset_Icc_self hu))).1
  have hh' : DifferentiableAt ℝ (fun s => couplingAt j p z (segmentAt k i s)) r :=
    (hh.differentiableAt le_rfl).comp r (segment_derivative k i r).differentiableAt
  exact hh'.hasDerivAt

theorem grid_frames (v : Gauge W φ m B (scale j)) {b : ℕ} (hB : b ≤ v.grid.k)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, ∀ᶠ u in 𝓝 r,
      Meter.Frame (v.samplesAt b p z c k i u) (trajectory p z k i u) ∧
      Meter.Safe (v.samplesAt b p z c k i u) (v.grid.t b) (anchor p z k i) M := by
  obtain ⟨M,_,_,h⟩ := v.grid_regular hB e w hT hs hc hd hi
  refine ⟨M,?_⟩
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu
  exact ⟨v.table_frame e w hT hs hd hi hu b,h.safe u hu⟩

end Gauge
end Critical.Shield.Method.Vary

