import Critical.RadialCompareOrigin

/-! A portion of the path may end strictly before the next record.
The same initial and current observations suffice for all such stops. -/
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



private theorem share {N M v : ℝ} (hn : 0 < N) (hm : M ≤ 2*N) (hv : 0 < v)
    (he : |2*Real.pi^2/v-M| ≤ N/4) : (2*Real.pi^2/N)/3 ≤ v := by
  have hh : 2*Real.pi^2/v ≤ N*3 := by linarith only [(abs_le.mp he).2,hm,hn]
  rw [div_le_iff₀ hv] at hh
  rw [div_div,div_le_iff₀ (by positivity)]
  simpa only [one_mul,mul_one,mul_comm v] using hh

theorem partial_hold (hR : 0 < R) (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ {L M q₀ q₁ a₀ a₁ μ₀ μ₁ d u : ℝ} {n : ℕ},
      N ≤ M → L ≤ 2*N → 0 < q₁ →
      |2*Real.pi^2/q₀-L| ≤ L/8 → |2*Real.pi^2/q₁-M| ≤ M/8 →
      d ∈ Ioc (0:ℝ) 1 → |a₀-d^2*μ₀| ≤ R/60*q₀ → |a₁-d^2*μ₁| ≤ R/60*q₁ →
      (n:ℝ) ≤ K*N^5 →
      (∃ r : Cap.HeldMean L M μ₀ μ₁, r.k ≤ n ∧ r.V = K*Real.exp (-c*N) ∧
        r.J = K*Real.exp (-c*N)) →
      u = a₀/q₀ → ∃ d : Cap.Hold R u a₁ q₁, d.a₁ = a₁ := by
  filter_upwards [Trajectory.StripChain.charge_eventually hK hc
    (show 0 < R/3 by positivity)] with N h
  intro L M q₀ q₁ a₀ a₁ μ₀ μ₁ d u n hm hl hv h₀ h₁ hd ha hb hn hr hu
  obtain ⟨r,hk,hV,hJ⟩ := hr
  have hp := h.1
  have hl' := r.order.trans hl
  have ht := h₁.trans (show M/8 ≤ N/4 by linarith only [hl'])
  refine ⟨⟨N,L,M,q₀,a₀,a₁,d,μ₀,μ₁,r,hp,hm,hl,h₀.trans (by linarith only [hl]),
    ht,hu,hd,ha,hb,?_,?_⟩,rfl⟩
  · have hc' : |2*Real.pi^2/(2*Real.pi^2/N)-N| ≤ N/4 := by
      have hh : 0 < 2*Real.pi^2 := by positivity
      rw [div_div_cancel₀ hh.ne',sub_self,abs_zero]
      positivity
    rw [hV,hJ]
    have hkn := (Nat.cast_le.mpr hk).trans hn
    refine (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left hm L)
      (by positivity : 0 ≤ K*Real.exp (-c*N))) le_rfl).trans
      ((h.2 hkn hl hc').trans ?_)
    exact (show R/3/60*(2*Real.pi^2/N) = R/60*((2*Real.pi^2/N)/3) by ring).trans_le
      (mul_le_mul_of_nonneg_left (share hp hl' hv ht) (by positivity))
  · rw [sub_self,abs_zero]
    positivity

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem reset (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup)
    (hm : MovingProbes m) (rates : Contact.Rates) (hR : 0 < R) (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ {L M B J : ℝ}
      (s₀ : Gauge W φ m B L) (s₁ : Gauge W φ m B M) {x₀ x₁ : State},
      N ≤ M → M ≤ L → L ≤ 2*N →
      Trajectory.Body.Safe β J L x₀ → Trajectory.Body.Safe β J M x₁ →
      ∀ {j₀ j₁ : ℕ} {t : ℝ},
      Face (s₀.sample x₀) t j₀ → Face (s₁.sample x₁) t j₁ →
      LowOrders (s₀.sample x₀) P j₀ t
        (coupling (s₀.sample x₀).i.strength (s₀.sample x₀).i.ε) rates →
      LowOrders (s₁.sample x₁) P j₁ t
        (coupling (s₁.sample x₁).i.strength (s₁.sample x₁).i.ε) rates →
      ∀ {n : ℕ}, (n:ℝ) ≤ K*N^5 →
      (∃ r : Cap.HeldMean L M (s₀.read x₀ j₀ t) (s₁.read x₁ j₁ t),
        r.k ≤ n ∧ r.V = K*Real.exp (-c*N) ∧ r.J = K*Real.exp (-c*N)) →
      ∀ {u : ℝ}, u = heightAt (s₀.sample x₀) P j₀ t/(s₀.sample x₀).i.variance →
      ∃ d : Cap.Hold R u (heightAt (s₁.sample x₁) P j₁ t) (s₁.sample x₁).i.variance,
        d.a₁ = heightAt (s₁.sample x₁) P j₁ t := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (clock_bound W φ q m)
  obtain ⟨D,hD⟩ := eventually_atTop.1 (scalm W φ q m hm rates hR)
  filter_upwards [partial_hold hR hK hc,eventually_ge_atTop A,eventually_ge_atTop D]
    with N he ha hd
  intro L M B J s₀ s₁ x₀ x₁ hn hl hL h₀ h₁ j₀ j₁ t hi hj ho hp n hk hr u hu
  have hu' : Real.exp t ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (s₁.face_nonpos hj)⟩
  exact he hn hL (s₁.sample x₁).i.variance_pos
    (hA L (ha.trans (hn.trans hl)) s₀ h₀) (hA M (ha.trans hn) s₁ h₁) hu'
    (hD L (hd.trans (hn.trans hl)) s₀ h₀ hi ho) (hD M (hd.trans hn) s₁ h₁ hj hp)
    hk hr hu

end Critical.Shield.Method.Vary.Gauge
