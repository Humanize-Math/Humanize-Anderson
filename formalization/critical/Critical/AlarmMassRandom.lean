import Critical.AlarmMassGuarded

/-! Only the random parts of the bulk remain: the error in the
connected third moment and the projected mean. Both are tested
only while the provisional variance bound holds. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained)

structure RandomTerms (A H : ℝ) : Prop where
  third : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    r.profile j x ≤ 1200/β/v.p.i.length → ∀ s : Finset (Grid 4),
    (∑ k ∈ s, multiplier v.p.a x k * |component (law P : Measure (Space Ω))
      (r.field j x) k - (r.profile j x)^2 * wick v.p.a x k|) ≤
        r.allowance (H/v.p.i.length) x
  mean : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    r.profile j x ≤ 1200/β/v.p.i.length →
    |Mass.factor v.p.a x *
      (∫ z, Kernel.constant (r.field j x) z ∂(law P : Measure (Space Ω))) +
      2*loop A*r.profile j x| ≤ r.allowance H x

theorem allowance_mul (c H x : ℝ) :
    r.allowance (c*H) x = c*r.allowance H x := by unfold allowance; ring

theorem allowance_le {H J : ℝ} (hh : H ≤ J) (x : ℝ) :
    r.allowance H x ≤ r.allowance J x := by
  have := v.p.i.length_pos
  unfold allowance
  gcongr

theorem allowance_base {H : ℝ} (hh : 0 ≤ H) (x : ℝ) :
    H/v.p.i.length ≤ r.allowance H x :=
  (le_add_of_nonneg_right (mul_nonneg hh (Real.exp_pos _).le)).trans
    (le_add_of_nonneg_right (mul_nonneg hh (Real.exp_pos _).le))

theorem RandomTerms.guarded {r : v.Retained} {A H E J : ℝ}
    (h : r.RandomTerms A H) (he : 0 ≤ E)
    (hu : ∀ x : ℝ, radiusTime x ≤ v.cut → edgeError v.p.a x A ≤ E)
    (h₁ : 6*H ≤ J) (h₂ : 12*(1200/β)*H ≤ J) (h₃ : 3*(1200/β)^2*E ≤ J) :
    r.Guarded A (J/v.p.i.length) := by
  intro j hj x hx hp
  let N := v.p.i.length
  have hn : 0 < N := v.p.i.length_pos
  have hβ := q.setup.beta
  have h₀ : 0 ≤ r.profile j x := variance_nonneg _ _
  have hb : 0 ≤ J := (by positivity : 0 ≤ 3*(1200/β)^2*E).trans h₃
  have h₄ (T : ℝ) (hh : T ≤ J) : r.allowance (T/N) x ≤ r.allowance (J/N) x :=
    r.allowance_le (div_le_div_of_nonneg_right hh hn.le) _
  constructor
  · intro s
    have hz := h₄ _ h₁
    rw [mul_div_assoc,r.allowance_mul] at hz
    linarith only [hz,h.third _ hj _ hx hp s]
  · have hz := h₄ _ h₂
    rw [show 12*(1200/β)*H/N = (12*(1200/β)/N)*H by ring,r.allowance_mul] at hz
    rw [abs_of_nonneg h₀]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4))
      (h.mean _ hj _ hx hp) (abs_nonneg _) (by positivity)) ?_
    change 4*(1200/β/N)*r.allowance H x ≤ r.allowance (J/N) x/3
    rw [show 4*(1200/β/N)*r.allowance H x =
      (12*(1200/β)/N*r.allowance H x)/3 by ring]
    exact div_le_div_of_nonneg_right hz (by norm_num)
  · change (r.profile j x)^2 * edgeError v.p.a x A ≤ _
    refine le_trans (mul_le_mul (pow_le_pow_left₀ h₀ hp 2) (hu x (r.below_cut hj hx.2))
      (by unfold edgeError; positivity) (sq_nonneg _)) ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (r.allowance_base (div_nonneg hb hn.le) x) (by norm_num))
    change (1200/β/N)^2 * E ≤ J/N/N/3
    calc
      _ = (3*(1200/β)^2*E)/N/N/3 := by ring
      _ ≤ _ := by gcongr

end Visit.Retained

theorem MassData.of_random (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (b n).p.a.ω = matrixSymbol (G n) ∧
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).RandomTerms (coefficient (G n)) (e n)) :
    MassData step := by
  obtain ⟨d,hd,h₀⟩ := Visit.Retained.edge_uniform step h hl hG (hc.mono fun _ hh => hh.2.1)
  have ht := ((he.const_mul 6).max (he.const_mul (12*(1200/β)))).max
    (hd.const_mul (3*(1200/β)^2))
  simp only [mul_zero,max_self] at ht
  refine MassData.of_guarded step h hl hG A ht ?_
  filter_upwards [hc,h₀] with n hn hd'
  exact ⟨hn.1,hn.2.2.1,hn.2.2.2.guarded hd'.1 hd'.2 ((le_max_left _ _).trans
    (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)⟩

end Critical.Shield.Alarm
