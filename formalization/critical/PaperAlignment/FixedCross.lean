import PaperAlignment.FixedPair
import PaperAlignment.FixedWeight
import PaperAlignment.FixedLimit

/-! The physical variation may be read at the measurement fixed at the
base point. No derivative of the measurement is subtracted here. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

variable {v : Input} {ε : ℝ} {k : Grid 4}


theorem atMatrix_line (k : Grid 4) (v : Input) (t : ℝ) :
    p.atMatrix (w+t • v).2.1 k w = p.fixedMode h v k t := by
  rw [p.atMatrix_eq h]
  rfl

theorem cross_price {C x : ℝ} (hC : 0 ≤ C) (v w : Input) (t : ℝ) :
    (|x| * Real.sqrt C*‖v‖)^2*t^2 = x^2*C*dist (w+t • v) w ^ 2 := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    mul_pow,mul_pow,Real.sq_sqrt hC,sq_abs,mul_pow,sq_abs]
  ring

include h in
theorem matrix_weighted (k : Grid 4) (v : Input) (hw : ∀ᶠ u in 𝓝 w, g.Room u) :
    ∃ B : ℝ → ℝ, Tendsto B (𝓝 0) (𝓝 0) ∧ ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ B t ∧
      MemLp (p.atMatrix (w+t • v).2.1 k (w+t • v) - p.atMatrix (w+t • v).2.1 k w) 2 ν₀ ∧
      MemLp (p.atMatrix w.2.1 k (w+t • v) - p.atMatrix w.2.1 k w) 2 ν₀ ∧
      (∫ z, ((p.atMatrix (w+t • v).2.1 k (w+t • v) z - p.atMatrix (w+t • v).2.1 k w z) -
        (p.atMatrix w.2.1 k (w+t • v) z - p.atMatrix w.2.1 k w z))^2 ∂ν₀) ≤
          B t^2*t^2 := by
  obtain ⟨C,hC,hb⟩ := p.matrix_second h
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  let B (t : ℝ) := crossCost t₀ (2*(t₀/β)) (kinetic (w+t • v).2.1) (kinetic w.2.1) k
  refine ⟨fun t => |B t| * Real.sqrt C * ‖v‖,?_,?_⟩
  · have hc : Tendsto B (𝓝 0) (𝓝 0) := cross_limit (y:=y) h v k
    simpa only [abs_zero,zero_mul] using ((hc.abs.mul_const (Real.sqrt C)).mul_const ‖v‖)
  filter_upwards [ht.eventually (matrix_open h hw)] with t htu
  obtain ⟨hu,hw₁,hw₂,hu₁⟩ := htu
  have hw₀ : Allows β w w.2.1 := (matrix_open h hw).self_of_nhds.2.2.2
  have hi := (hb hu k w.2.1 hw₂ hw₀).2 (w+t • v).2.1 hu₁ hw₁
  refine ⟨mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _),
    (p.atMatrix_lp hu hu₁ k).sub (p.atMatrix_lp h hw₁ k),
    (p.atMatrix_lp hu hw₂ k).sub (p.atMatrix_lp h hw₀ k),?_⟩
  rw [cross_price hC v w t]
  exact hi

theorem secant_fixed (hw : ∀ᶠ u in 𝓝 w, g.Room u) (he : 0 < ε)
    {F : (ℕ → Ω) → ℝ} (hF : Measurable F) (hk : 0 ≤ K) (hf : ∀ z, |F z| ≤ K)
    (ha : ∀ᶠ t in 𝓝[>] (0:ℝ), |∫ z, F z*p.modeSecant h v k t z ∂ν₀| ≤ ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      |∫ z, F z*((p.atMatrix w.2.1 k (w+t • v) z - p.observedMode k w z)/t) ∂ν₀| ≤ 2*ε := by
  obtain ⟨B,hB,hg⟩ := p.matrix_weighted h k v hw
  have hh : Tendsto (fun t => K * B t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hB.const_mul K
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  filter_upwards [(ht.eventually hw).filter_mono nhdsWithin_le_nhds,ha,(hg.and (hh.eventually (ge_mem_nhds he))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t htest hs ht' hpos
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,hc⟩ := ht'
  have hr := (htest : g.Room (w+t • v))
  simp only [p.atMatrix_line h k v t,p.atMatrix_self hr k,p.atMatrix_self h k] at h₂ h₃ h₄
  exact secant_shift (t:=t) (U:=B t) (μ:=ν₀) hF hk hf hpos h₁ hc h₂ h₃ h₄ hs

end Shot
end Gauge
end Critical.Shield.Method.Vary
