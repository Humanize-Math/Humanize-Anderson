import Critical.RadialCompareRead
import Critical.RadialCompareHold

/-! The endpoint of a transported physical reading can be reset
at any face of the shorter history. -/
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



open Trajectory

theorem face_nonpos (s : Gauge W φ m B N) (hi : Face (s.sample x) t j) : t ≤ 0 := by
  have hh := hi.inside.2.trans ((s.sample x).r.log_terminal _)
  rw [MeanPath.final_radius] at hh
  exact hh.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.setup.beta.le) s.pos.le)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem hold_eventually (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup)
    (hm : MovingProbes m) (rates : Contact.Rates) (hR : 0 < R) (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ {B J : ℝ} (s : Gauge W φ m B N) {x : State}, Trajectory.Body.Safe β J N x →
      ∀ {j : ℕ} {t : ℝ}, Face (s.sample x) t j →
      LowOrders (s.sample x) P j t (coupling (s.sample x).i.strength (s.sample x).i.ε) rates →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        {L₀ q₀ a₀ u : ℝ} {p : StripChain E (-L₀) (-N)} {v : E} {z w : ℕ → ℝ},
      p.Travels v z w (K*Real.exp (-c*N)) →
      (∀ l < p.n, |z (l+1)-w l| ≤ K*Real.exp (-c*N)) →
      (p.n:ℝ) ≤ K*N^5 → L₀ ≤ 2*N →
      |2*Real.pi^2/q₀-L₀| ≤ N/4 →
      |2*Real.pi^2/(s.sample x).i.variance-N| ≤ N/4 →
      u = a₀/q₀ → |a₀-Real.exp t^2*z 0| ≤ R/60*q₀ → z p.n = s.read x j t →
      ∃ d : Cap.Hold R u (heightAt (s.sample x) P j t) (s.sample x).i.variance,
        d.a₁ = heightAt (s.sample x) P j t := by
  filter_upwards [scalm W φ q m hm rates hR,StripChain.hold_eventually hK hc hR]
    with N h₁ h₂
  intro B J s x hx j t hi ho E _ _ _ L₀ q₀ a₀ u p v z w ht hj hn hl ha hb hu he hz
  have hd : Real.exp t ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (s.face_nonpos hi)⟩
  refine h₂ ht hj hn hl ha hb hu hd he ?_
  rw [hz]
  exact h₁ s hx hi ho

end Critical.Shield.Method.Vary.Gauge
