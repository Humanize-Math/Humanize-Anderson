import Critical.MeterRegular

/-! A strict derivative of any version of the updated potential on a
measurable good set gives the directional derivative of the actual
potential. The exceptional set for matching versions may depend on the
parameter. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

private theorem strict_limit {F : Input → UnitTorusOperator}
    {D : Input →L[ℝ] UnitTorusOperator} (hd : HasStrictFDerivAt F D w) (v : Input) :
    Tendsto (fun p : Input × ℝ => p.2⁻¹ • (F (p.1+p.2 • v) - F p.1)) (offsets w) (𝓝 (D v)) := by
  have hk := (offsets_move (x := w) v).prodMk_nhds offsets_base
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let a := ε/(1+‖v‖)
  have ha : 0 < a := by unfold a; positivity
  have hh : a*‖v‖ < ε := by
    calc
      _ < a*(1+‖v‖) := mul_lt_mul_of_pos_left (by linarith) ha
      _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hk.eventually (hd.isLittleO.def ha),self_mem_nhdsWithin] with p hp hb
  have ht : p.2 ≠ 0 := hb
  change ‖F (p.1+p.2 • v) - F p.1 - D (p.1+p.2 • v - p.1)‖ ≤
    a*‖p.1+p.2 • v - p.1‖ at hp
  rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs] at hp
  rw [dist_eq_norm,show p.2⁻¹ • (F (p.1+p.2 • v)-F p.1) - D v =
      p.2⁻¹ • (F (p.1+p.2 • v)-F p.1-p.2 • D v) by
    rw [smul_sub _ _ (p.2 • D v),inv_smul_smul₀ ht]]
  refine lt_of_le_of_lt (norm_smul_le p.2⁻¹ (F (p.1+p.2 • v)-F p.1-p.2 • D v)) ?_
  rw [Real.norm_eq_abs,abs_inv,inv_mul_lt_iff₀
      (abs_pos.mpr ht)]
  exact hp.trans_lt ((show a*(|p.2| *‖v‖) = |p.2| *(a*‖v‖) by ring).trans_lt
    (mul_lt_mul_of_pos_left hh (abs_pos.mpr ht)))

theorem Differential.of_version {E : Set (ℕ → Ω)}
    {F : (ℕ → Ω) → Input → UnitTorusOperator}
    {D : (ℕ → Ω) → Input →L[ℝ] UnitTorusOperator}
    (hs : ∀ᶠ u in 𝓝 w, ∀ᵐ z ∂(ν₀).restrict E, F z u = s.potentialAt j u z)
    (hd : ∀ᵐ z ∂(ν₀).restrict E, HasStrictFDerivAt (F z) (D z) w)
    (v : Input) : s.Differential j w v E (fun z => D z v) := by
  intro a ha
  have h₁ := (offsets_base.comp ha).eventually hs
  have h₂ := ((offsets_move v).comp ha).eventually hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h₁.and h₂)
  filter_upwards [hd,ae_all_iff.mpr (fun n : Set.Ici N =>
    ((hN n.val n.property).1.and (hN n.val n.property).2))] with z hz h₃
  apply ((strict_limit hz v).comp ha).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨h₄,h₅⟩ := h₃ ⟨n,hn⟩
  simp only [Function.comp_apply,Subtype.coe_mk] at h₄ h₅ ⊢
  rw [h₄,h₅]

end Gauge
end Critical.Shield.Method.Vary
