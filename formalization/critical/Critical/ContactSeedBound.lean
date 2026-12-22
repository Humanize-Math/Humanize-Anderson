import Critical.ContactSeedSlot

/-! Compare the actual screened field with the linear Gaussian
field, removing the constant drift separately in each slot. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

theorem start_bound (φ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ)
    {α : ℝ} (hα : 0 < α) (hB : 0 < B) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope)
      {L c : ℝ}, v.p.Born W φ L B c →
      let i := v.p.i
      let g := coupling i.strength i.ε
      let r := Real.exp (start v)
      let ht := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start v)))
      i.ε * (2*(φ.radius+3)) < 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      g ≤ 1 → |c-1| < J*g^2/i.ε^2 → ∀ u : Fin n → UnitTorus × UnitTorus,
      ‖uvOrderedCumulant (supply P) (fun j => startEntry ht v (u j))‖ ≤
        C*g^(n+1)/r^(6*n) := by
  have hn' : 0 < n := by omega
  obtain ⟨A,hA,hg⟩ := raw_bound φ hα n
  obtain ⟨D,hD,hd⟩ := clip_bound φ hB hα hn'
  obtain ⟨Q,hQ,hq⟩ := quad_bound φ m J hα hn'
  refine ⟨_,seedPrice_nonneg (n := n) hA (add_nonneg hQ hD),?_⟩
  intro Ω _ P W s v L c hc i g r ht hclear hπ ht' hg' hm u
  have hr : 0 < r := Real.exp_pos _
  have hp : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he := (start_small hc).1
  let W₀ := Seed.copy W 0
  let Y (j) := rawEntry i ht (u j) ∘ Resampling.field φ W₀ i
  refine seed_price hA (add_nonneg hQ hD) hr hp hg' hn _ Y
    (fun j => drift c (α*r^2) (u j)) (fun _ => start_meas hc.origin _ _)
    (fun j => (raw_meas i ht (u j)).comp (Resampling.field_measurable φ W₀ i))
    (fun _ => start_mem hc.origin _ _) (raw_zero W₀ φ i ht hn u)
    (fun j => hg W₀ i hr (by linarith only [ht']) (u j)) ?_
  intro j
  have h₁ := hq W v hc hclear hπ ht' hg' hm (u j)
  have h₂ := hd W₀ i hclear hr he ht' (u j)
  rw [add_mul,add_mul]
  exact slot_error hc ht (u j) (by positivity) (by positivity) hn' h₁ h₂

end Critical.Shield.Alarm.OffBall.Source.Boot
