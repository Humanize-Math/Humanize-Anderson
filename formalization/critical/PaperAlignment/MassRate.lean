import Critical.AlarmBridgeRaySlope

noncomputable section
namespace Critical.Trajectory.Chart.Response
open PAM4D FixedMass MeasureTheory Filter Readout Set
open scoped FixedMass InnerProductSpace Topology NNReal
local instance massRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000

variable {Z : Type} [MeasurableSpace Z] {A : ℝ → Z → Hamiltonian}
  (h : Response A) (μ : Measure Z) [IsProbabilityMeasure μ]
  {c k l r S q R : ℝ} {F : ℝ → ℝ}

theorem scaled_negative (hk : 0 < k) (ht : k ≤ S) (hq : 0 < q) {Q : ℝ} (hq' : q ≤ Q)
    (hr : 2*R*q ≤ 1) (eq : ∀ c ∈ Icc l r, F c = S/q*h.mean μ k c) :
    ∀ᵐ c : ℝ, c ∈ Ioo l r → |F c| < R → h.responsive μ k c → deriv F c ≤ -(S/Q/8) := by
  obtain ⟨_,hl⟩ := h.lipschitz μ k
  filter_upwards [hl.ae_differentiableAt_real] with c hd hc hf hb
  have hh := h.derivative_bound μ hd.hasDerivAt hb
  rw [eq c (Ioo_subset_Icc_self hc)] at hf
  have hv := h.projection μ hk (h.projected_mean μ hk ht hq hr hf.le)
  have hu : deriv (h.mean μ k) c ≤ -(1/8) := by linarith only [hv,(abs_le.mp hh).1]
  have he : F =ᶠ[𝓝 c] fun x => S/q*h.mean μ k x :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hc.1 hc.2)).mono
      fun x hx => eq x (Ioo_subset_Icc_self hx)
  rw [he.deriv_eq,(hd.hasDerivAt.const_mul (S/q)).deriv]
  have hs := hk.trans_le ht
  have hb₀ := div_le_div_of_nonneg_left hs.le hq hq'
  linarith only [mul_le_mul_of_nonneg_left hu (div_nonneg hs.le hq.le),hb₀]

end Critical.Trajectory.Chart.Response

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance massRateRayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {l r R C : ℝ} {f : ℝ × ℝ → State}

private theorem variance_upper_rate (b : MassRay W φ m B N) (hn : 0 < N)
    (hu : b.p.i.strength ≤ 2*Real.pi) :
    b.p.i.variance ≤ (2*Real.pi)^2/N := by
  change (b.p.i.strength / Real.sqrt b.p.i.length)^2 ≤ _
  rw [b.p.size.length,div_pow,Real.sq_sqrt hn.le]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ b.p.i.coupling_pos.le hu 2) hn.le

def massRate (β N : ℝ) := MassRay.price β N / ((2*Real.pi)^2/N) / 8

theorem massRate_pos {β N : ℝ} (hN : 0 < N) : 0 < massRate β N := by
  have ht : 0 < MassRay.price β N := RealAxis.HeatSymbol.time_pos _
  unfold massRate
  positivity

theorem mass_motion_scaled (norms : Collar.normalized m) (ho : l ≤ r)
    (hs : ∀ a ∈ Rect l r, Trajectory.Body.Safe β J N (f a))
    (hm : ∀ t c : ℝ, f (t,c) = (c,(f (t,l)).2))
    (hR : 0 < R) (hr : 2*R*(2*Real.pi)^2 ≤ N)
    (hc : 0 ≤ C)
    (hC : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc l r,
      |s.terminalTest f t c - s.terminalTest f u c| ≤ C * |t-u|)
    (hb : ∀ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, ∀ᵐ c : ℝ, c ∈ Ioo l r →
      Interior (s.sample (f (t,c))) P R (s.terminalTest f t c) → |s.terminalTest f t c| < R →
      s.feedback norms (f (t,l)) (hs (t,l) ⟨ht,left_mem_Icc.mpr ho⟩) c) :
    s.Motion f l r R (massRate β N) C := by
  have ht := RealAxis.HeatSymbol.time_pos (β*N)
  have he (t : ℝ) (hz : t ∈ Icc (0:ℝ) 1) (c : ℝ) (h : c ∈ Icc l r) :
      let b := s.massRay (hs (t,l) ⟨hz,left_mem_Icc.mpr ho⟩)
      s.terminalTest f t c = MassRay.price β N / b.p.i.variance * b.observation norms c := by
    intro b
    have hu := (hs (t,c) ⟨hz,h⟩).mass
    rw [hm t c] at hu
    rw [terminalTest,hm t c]
    exact s.ray_read norms (hs (t,l) ⟨hz,left_mem_Icc.mpr ho⟩) hu
  let μ : Measure (ℕ → Ω) := Seed.product P
  let k := MassRay.factor β N
  refine ⟨massRate_pos s.pos,hc,?_,hC,?_⟩
  · intro t h
    let b := s.massRay (hs (t,l) ⟨h,left_mem_Icc.mpr ho⟩)
    exact (b.slice norms).response.on_segment μ k (he t h)
  intro t h
  let b := s.massRay (hs (t,l) ⟨h,left_mem_Icc.mpr ho⟩)
  have hq := variance_upper_rate b s.pos b.p.size.strength
  have hu : 2*R*b.p.i.variance ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_one s.pos).mpr hr
  have hk : 0 < k := cutoffGreenSymbol_pos ht zero_lt_one
  have hk' : k ≤ MassRay.price β N := cutoffGreenSymbol_le_time zero_lt_one
  have hd := (b.slice norms).response.scaled_negative μ hk hk' b.p.i.variance_pos hq hu (he t h)
  filter_upwards [hd,hb t h] with c h₁ h₂
  exact fun hi hi' h₃ => h₁ hi h₃ (h₂ hi hi' h₃)

end Gauge
end Critical.Shield.Method.Vary
