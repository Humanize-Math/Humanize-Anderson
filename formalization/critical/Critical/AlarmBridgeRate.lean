import Critical.AlarmBridgeArc

/-! A deterministic modulus for normalized terminal means, uniform
over all records on the same mesh. No uniformity in the cutoff is
needed for the existence and regularity of the zero curve. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 245000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Along
variable {L : ℝ} {i : Cutoff} {r : Mesh q.setup N (micro (L+1) B i)}
    {p v : Record.Point N L} {a b : Course (Space Ω) m} {j : ℕ}

open RealAxis.HeatSymbol

theorem At.terminal (h : At W φ m r p a) :
    ∃ x : Contact (ℕ → Ω) β, x.a = matrixHeat p.G (cube p) ∧ x.b = snapshot W a r.k ∧
      x.s = -r.logPoint r.k ∧
      terminalValue a P = (p.g^2)⁻¹ * arcMean x.a x.b (Seed.product P) (r.logPoint r.k) := by
  obtain ⟨⟨x,ha,hb,hs⟩,he⟩ := h.arc le_rfl (r.arc_left r.k)
  refine ⟨x,ha,hb,by rw [← hs,neg_neg],?_⟩
  rw [terminalValue,h.same.1,h.same.2.1,h.same.2.2,he,ha,hb,div_eq_inv_mul]
  rfl

private theorem scale_sub {x y u v e H A D : ℝ} (hh : 0 ≤ H)
    (hu : |u| ≤ H) (he : |u-v| ≤ e) (ha : |y| ≤ A) (hd : |x-y| ≤ D*e) :
    |u*x - v*y| ≤ (H*D+A)*e := by
  rw [show u*x - v*y = u*(x-y)+(u-v)*y by ring,add_mul,mul_assoc,mul_comm A e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hu hd (abs_nonneg _) hh)
    (mul_le_mul he ha (abs_nonneg _) ((abs_nonneg _).trans he))

theorem terminal_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (r : Mesh q.setup N (micro (L+1) B i)) (hn : 0 < (⌊i.length⌋₊ : ℝ)) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p v : Record.Point N L} {a b : Course (Space Ω) m},
      At W φ m r p a → At W φ m r v b →
      ∀ {ε : ℝ}, 0 ≤ ε → (∀ k l, |p.G k l - v.G k l| ≤ ε) →
      (∀ z, ‖(incoming W φ B p).V (restore W z) - (incoming W φ B v).V (restore W z)‖ ≤ ε) →
      (p.g^2)⁻¹ ≤ H → |(p.g^2)⁻¹ - (v.g^2)⁻¹| ≤ ε →
      |terminalValue a P - terminalValue b P| ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := phase_cost W φ m r hn le_rfl
  let s := -r.logPoint r.k
  let M := q.setup.potential/micro (L+1) B i
  let U := time s/β
  let A := Contact.multiplier s * (U + |cutoffGreenSymbol (time s) 1|)
  let D := Contact.multiplier s * (U*(8*(1+M*U)+U)*C)
  have hc := zero_le_one.trans hC
  have hm : 0 ≤ M := div_nonneg q.setup.bound ((r.pos 0).trans_eq r.start).le
  have hu : 0 ≤ U := div_nonneg (time_pos _).le q.beta.le
  have hp := Contact.multiplier_nonneg s
  have ha : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨H*D+A,by positivity,?_⟩
  intro p v a b h₁ h₂ ε he hG hv hv₁ hv₂
  obtain ⟨x,hx,hb,hs,eq⟩ := h₁.terminal
  obtain ⟨y,hy,hb',hs',eq'⟩ := h₂.terminal
  have hd₁ : x.b.ref.D = (matrixKinetic p.G (cube p)).D := by rw [hb]; exact h₁.kinetic r.k
  have hd₂ : y.b.ref.D = (matrixKinetic v.G (cube v)).D := by rw [hb']; exact h₂.kinetic r.k
  have hh : y.a.ω 0 = 1 := by rw [hy]; simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have hA := y.arc_bound_time (Seed.product P) hh hs'
  have hD := x.arc_variation (M := M) (Seed.product P) y (cube p) (cube v) hx hy hd₁ hd₂ hs hs'
    (mul_nonneg hc he) (fun k l => (hG k l).trans (le_mul_of_one_le_left he hC))
    (fun z => by rw [hb,hb']; exact h h₁ h₂ z he hG (hv z))
    (fun z => by rw [hb']; exact h₂.bound le_rfl z)
  rw [neg_neg] at hA hD
  rw [eq,eq']
  exact scale_sub (D := D) hH (by rwa [abs_of_nonneg (by positivity : 0 ≤ (p.g^2)⁻¹)])
    hv₂ hA (hD.trans_eq (by unfold D U s M; ring))

end Along
end Critical.Shield.Method.Vary

