import Critical.FastMeterFlat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastMeterGridInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Only segments with nonzero speed incur a charge. In particular no
stochastic regularity is requested of a zero-length direction. -/
def Pricing (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (K N δ D ξ : ℝ) : Prop :=
  0 < Meter.arcWeight N j p z (count N) →
  ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.Sheet p z c (count N) i r K N δ D ξ)

theorem Pricing.charged (h : v.Pricing R T p z K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hn : 0 < N) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hw : 0 < Meter.arcWeight N j p z (count N)) :
    v.Charged R T p z K N δ D₀ ξ := by
  refine LocalChecks.charged ?_ e w hT hn hs
  intro c hc hd i hi a hm
  have he := fun t ht => (hd t ht).1
  filter_upwards [h hw c hc hd i hi hm,v.line_regular e w hT hc he hi] with r h₁ h₂ hr b Z L hp
  obtain ⟨hb,hc'⟩ := (h₁ hr).some.checked e w hT hs hc he hi hr hn hw
    (hm _ (Ioo_subset_Icc_self hr)) (h₂ hr) hp
  exact ⟨hb,fun _ => hc'⟩

theorem flat_tests (h : v.Transverse J R A M₀ T) (e : Ends β M₀ j p z)
    (hn : 0 < N) (hw : ¬0 < Meter.arcWeight N j p z (count N))
    (F : State → Coordinates.Kinetic → Fast) :
    v.ZeroTests R T p z F K N δ := by
  intro c hc hd i hi a _
  have hp : 0 < GridLine.part (count N) :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi))
  have hz : Secant.weight N (firstChange j p z) (secondChange p z) ≤ 0 :=
    le_of_not_gt fun hh => hw (mul_pos hp hh)
  have hy : firstChange j p z = 0 := abs_nonpos_iff.mp
    ((le_add_of_nonneg_right (mul_nonneg hn.le (norm_nonneg _))).trans hz)
  rw [Secant.weight,hy,abs_zero,zero_add] at hz
  have hx : secondChange p z = 0 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hz hn)
  have hf (t y : ℝ) : curve j p z (t,y) = curve j p z (0,y) := by
    unfold firstChange at hy
    unfold secondChange at hx
    simp only [curve,Link.time,matrix,hy,hx,mul_zero,smul_zero]
  obtain ⟨_,_,h₀⟩ := h.2 e
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : c t = c 0 :=
    h₀.constant_mass h.1.ridge.positive hf hc.choose_spec.continuous hd ht
  simp only [hy,hx,Secant.normalize,smul_zero,Secant.weight,abs_zero,norm_zero,mul_zero,
    add_zero,show ((0:ℝ),(0:Coordinates.Kinetic)) = (0:Fast) from rfl]
  refine constant_tests ?_ _
  intro t ht
  unfold sectionAt
  rw [hf,hf (segmentAt _ _ 0),hg _ (segment_mem hi ht),
    hg _ (segment_mem hi (left_mem_Icc.mpr zero_le_one))]

theorem Pricing.zero (h : v.Pricing R T p z K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (d : v.Transverse J R A M₀ T)
    (hn : 0 < N) (hl : N ≤ scale j) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : Meter.Control D₀ C) (hk : 0 ≤ K) (hb : Meter.Budget C D₀ K N δ ξ) :
    v.ZeroTests R T p z (project N (v.readings N)) K N δ := by
  by_cases hw : 0 < Meter.arcWeight N j p z (count N)
  · have g := h.charged e d.1.range d.1.positive hn hs hw
    exact (g.measured e d.1.range d.1.positive hn hs).zero hc hn hk hb e d.1.range hl
  exact flat_tests d e hn hw _

end Gauge
end Critical.Shield.Method.Vary

