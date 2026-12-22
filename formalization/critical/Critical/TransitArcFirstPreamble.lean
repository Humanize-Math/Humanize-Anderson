import Critical.TransitArcCouplingSlope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

theorem first_range (hn : 0 < N) (hl : N ≤ M) (hu : M ≤ 2*N) (hx : Inside M x) :
    |x.2.1| ≤ 800/Real.sqrt N ∧ N*x.2.1^2 ∈ Icc (2:ℝ) 64 := by
  have hm := hn.trans_le hl
  have hp := Real.sqrt_pos.mpr hm
  have h₁ : 2 ≤ x.2.1 * Real.sqrt M := Real.two_le_pi.trans hx.strength.1
  have h₂ : x.2.1 * Real.sqrt M ≤ 8 := by linarith only [hx.strength.2,Real.pi_le_four]
  have hg := pos_of_mul_pos_left (show 0 < x.2.1 * Real.sqrt M by linarith only [h₁]) hp.le
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₁ 2
  have hb := pow_le_pow_left₀ (mul_pos hg hp).le h₂ 2
  rw [mul_pow,Real.sq_sqrt hm.le] at ha hb
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_pos hg,le_div_iff₀ (Real.sqrt_pos.mpr hn)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) hg.le).trans (h₂.trans (by norm_num))
  · linarith only [ha,mul_le_mul_of_nonneg_left hu (sq_nonneg x.2.1)]
  linarith only [hb,mul_le_mul_of_nonneg_left hl (sq_nonneg x.2.1)]

theorem first_box {D u x : ℝ} (hd : 65 ≤ D) (hx : x ∈ Icc (2:ℝ) 64)
    (hu : |u-x| ≤ 1) (ha : ‖a‖ ≤ Meter.radius) : (u,a) ∈ Meter.box D := by
  have hh : 1/D ≤ 1 := (div_le_self zero_le_one (by linarith only [hd]))
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact hh.trans (by linarith only [hx.1,(abs_le.mp hu).1])
  · change u ≤ D
    linarith only [hx.2,(abs_le.mp hu).2,hd]
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact ha)

variable {D₁ ε H : ℝ}

theorem first_preamble
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hm : D₀/scale j ≤ 1/128) (hm' : D₀/scale j ≤ Meter.radius)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 0 < N)
    (hl : N ≤ scale j) (hu : scale j ≤ 2*N) (hw : 0 < Meter.arcWeight N j p z k)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (he : ∀ᶠ u in 𝓝 r,
      Meter.Frame (v.samplesAt 0 p z c k i u) (trajectory p z k i u) ∧
      Meter.Safe (v.samplesAt 0 p z c k i u) (v.grid.t 0) (anchor p z k i) M)
    (hp : Meter.Mark pulse₀)
    (hz : ∀ᵐ y ∂law₀, HasDerivAt (fun u => Meter.reaction (v.samplesAt 0 p z c k i u)
      (v.grid.t 0) (anchor p z k i) y) (pulse₀ y) r)
    (hD : 65 ≤ D₁) (hH : 1 ≤ H) (hε : ε ≤ 1) (hs : ((scale j)^4)⁻¹ ≤ ε)
    (h₁ : N*(6*(800/Real.sqrt N)*R+3*R^2) ≤ ε)
    (h₂ : 2*N*(800/Real.sqrt N)^2+ε ≤ H)
    (hR : 0 < R)
    (h₃ : let y := physicalLine j p z c k i r
          ScatterCost law₀ (v.firstSquare (anchor p z k i) y)
            (Alarm.Mass.price (capLimit B (scale j)) y.2.1 (scale j)) R)
    (h₄ : let l := lineSlope j p z k i r
          let σ := Meter.arcWeight N j p z k / N
          ScatterCost law₀ (v.firstMark (anchor p z k i) (normalizedDirection N j p z k)
            (physicalLine j p z c k i) σ r)
            (Alarm.Mass.price (|σ⁻¹| * (thresholdSlope (scale j) B*|l|)) (σ⁻¹*l) (scale j)) R) :
    v.Preamble p z c k i r N D₁ ε H := by
  have ht := Ioo_subset_Icc_self hr
  obtain ⟨hg,hx⟩ := first_range hn hl hu (hf.domain _ ht)
  have ha : v.StartTests (physicalLine j p z c k i)
      (anchor p z k i) (normalizedDirection N j p z k)
      (Meter.arcWeight N j p z k / N) r (lineSlope j p z k i r) (800/Real.sqrt N) R :=
    ⟨by positivity,hR,hg,line_slope e w (by linarith only [q.short]) hm hi hr hn hl hw,h₃,h₄⟩
  refine ⟨⟨_,_,ha,h₁,h₂⟩,hH,hs,?_,?_⟩
  · exact first_box hD hx (by rw [sub_eq_zero.mpr (by rfl),abs_zero]; exact zero_le_one)
      ((e.matrix_close (segment_mem hi ht)).trans hm')
  have hc := ha.gap (Hs:=M) hf.domain hf.lip hr hf.smooth
    (he.mono (fun _ hu => ⟨hu.1,hu.2.origin⟩)) hf.mass hf.clamp hp hz
  refine first_box hD hx ?_ ((at_node e hi).trans hm')
  rw [← mul_sub,abs_mul,abs_of_pos hn]
  exact (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hc) hn.le).trans (h₁.trans hε)

end Gauge
end Critical.Shield.Method.Vary
