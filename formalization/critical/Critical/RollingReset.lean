import Critical.RollingCharge

/-! Initial and terminal faces may be chosen independently, including
a face preceding the last insertion of the initial mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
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
  {D : Set ℝ} {R c : ℝ} {x : Trajectory.Body} {j : ℕ} {t : ℝ}
open MeanPath
local notation "State" => Trajectory.Body



variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem reset_faces (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup)
    (hm : MovingProbes m) (rates : Contact.Rates) (hR : 240 ≤ R) (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ {L M B J : ℝ}
      (s₀ : Gauge W φ m B L) (s₁ : Gauge W φ m B M) {x₀ x₁ : State},
      N ≤ M → M ≤ L → L ≤ 2*N →
      Trajectory.Body.Safe β J L x₀ → Trajectory.Body.Safe β J M x₁ →
      ∀ {j j₀ j₁ : ℕ} {t μ : ℝ},
      Face (s₀.sample x₀) t j₀ → Face (s₁.sample x₁) t j₁ →
      LowOrders (s₀.sample x₀) P j₀ t
        (coupling (s₀.sample x₀).i.strength (s₀.sample x₀).i.ε) rates →
      LowOrders (s₁.sample x₁) P j₁ t
        (coupling (s₁.sample x₁).i.strength (s₁.sample x₁).i.ε) rates →
      |s₀.read x₀ j₀ t - μ| ≤ K*Real.exp (-c*N) →
      |heightAt (s₀.sample x₀) P j t - heightAt (s₀.sample x₀) P j₀ t| ≤ (s₀.sample x₀).i.variance →
      ∀ {n : ℕ}, (n:ℝ) ≤ K*N^5 →
      (∃ r : Cap.HeldMean L M μ (s₁.read x₁ j₁ t),
        r.k ≤ n ∧ r.V = K*Real.exp (-c*N) ∧ r.J = K*Real.exp (-c*N)) →
      ∀ {u : ℝ}, u = heightAt (s₀.sample x₀) P j t/(s₀.sample x₀).i.variance →
      ∃ d : Cap.Hold R u (heightAt (s₁.sample x₁) P j₁ t) (s₁.sample x₁).i.variance,
        d.a₁ = heightAt (s₁.sample x₁) P j₁ t := by
  have hR' : 0 < R := by linarith
  obtain ⟨A,hA⟩ := eventually_atTop.1 (clock_bound W φ q m)
  obtain ⟨D,hD⟩ := eventually_atTop.1 (scalm W φ q m hm rates (half_pos hR'))
  obtain ⟨E,hE⟩ := eventually_atTop.1 (scalm W φ q m hm rates hR')
  filter_upwards [partial_hold hR' hK hc,eventually_ge_atTop A,eventually_ge_atTop D,
    eventually_ge_atTop E,one_charge (K := K) hc]
    with N he ha hd hb he'
  intro L M B J s₀ s₁ x₀ x₁ hn hl hL h₀ h₁ j j₀ j₁ t μ hi hj ho hp hm' hj' n hk hr u hu
  have hu' : Real.exp t ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (s₁.face_nonpos hj)⟩
  have hh := hA L (ha.trans (hn.trans hl)) s₀ h₀
  have hc' := first_error hR (s₀.sample x₀).i.variance_pos hu' hj'
    (hD L (hd.trans (hn.trans hl)) s₀ h₀ hi ho) (hm'.trans (he' s₀.pos hL hh))
  exact he hn hL (s₁.sample x₁).i.variance_pos
    (hA L (ha.trans (hn.trans hl)) s₀ h₀) (hA M (ha.trans hn) s₁ h₁) hu'
    hc' (hE M (hb.trans hn) s₁ h₁ hj hp)
    hk hr hu

end Critical.Shield.Method.Vary.Gauge
