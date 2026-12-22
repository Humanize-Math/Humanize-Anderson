import Critical.AlarmMassClip
import Critical.AlarmMassPairings

/-! Charges on a physical prefix. No occurrence of the difference
between two variances, or its derivative, remains in the input. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Modes Readout Seed Set Mass
open scoped FixedMass InnerProductSpace Topology

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Course.Origin

theorem clip_eq {p : Course (Space Ω) m} (h : p.Origin W φ L B) :
    ∃ c : ℝ, ∀ z, Visit.Retained.clipping p z = truncation W φ p.i B z - c := by
  obtain ⟨_,i,c,_,G,hG,hn,r,_,_,_,_,_,hp⟩ := h
  have he (z : Space Ω) : (p.pre 0).V z = -initialEffectivePotential B p.i.strength p.i.ε
      (c-1) (Resampling.field φ (Seed.copy W 0) p.i z) := by
    rw [hp]
    rfl
  refine ⟨c-1,?_⟩
  intro z
  let f := clampedPotential B p.i.strength p.i.ε (Resampling.field φ (Seed.copy W 0) p.i z)
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  have hi : Integrable (fun y => (f y).re) :=
    (Complex.continuous_re.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Visit.Retained.clipping,he,ContinuousLinearMap.neg_apply,inner_neg_right,
    Complex.neg_re,neg_neg,initialEffectivePotential,constant_integral,truncation_eq]
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply,Complex.sub_re,
    Complex.ofReal_re]
  change ((∫ y, (f y).re-(c-1)) - linear p.i z) = ((∫ y, (f y).re) - linear p.i z)-(c-1)
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
  ring

end Course.Origin

namespace Visit.Retained
variable (r : v.Retained) (h : v.p.Origin W φ L B)

def firstPrice (B : ℝ) :=
  price (B/v.p.i.ε^2) (coupling v.p.i.strength v.p.i.ε) v.p.N

def First (h : v.p.Origin W φ L B) (H : ℝ) :=
  ∃ c ρ : ℝ, 0 < ρ ∧
    (1+ρ)*(2*(firstPrice (v := v) B) + 2*(∫ z, (r.quadratic h z - c)^2
      ∂(law P : Measure (Space Ω)))) + ρ^2 * (v.p.i.strength^2/v.p.i.length) ≤ ρ*H

include h in
theorem first_square {H : ℝ} (hh : r.First h H) :
    Change (law P : Measure (Space Ω)) (linear v.p.i)
      (fun z => clipping v.p z + r.quadratic h z) H := by
  let μ := (law P : Measure (Space Ω))
  obtain ⟨c,ρ,hρ,hh⟩ := hh
  obtain ⟨a,ha⟩ := h.clip_eq
  obtain ⟨h₁,h₂⟩ := truncation_square h.start
  obtain ⟨hl,he⟩ := gaussian W v.p.i
  let f := truncation W φ v.p.i B
  let g (z : Space Ω) := r.quadratic h z - c
  have hf : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq (truncation_meas W φ v.p.i B).aestronglyMeasurable).mpr h₁
  have hh' (z : Space Ω) :
      clipping v.p z + r.quadratic h z - (c-a) = f z + g z := by
    rw [ha]; unfold f g; ring
  have ht := ((r.x_square h (Nat.zero_le _) r.start_left).sub hl).sub (memLp_const (c-a))
  have hs : MemLp (fun z => f z+g z) 2 μ := by
    have hh₀ : (fun z => f z+g z) =
        (r.X 0 (r.logRadius 0) - linear v.p.i - fun _ => c-a) := by
      funext z
      exact ((congrArg (· - (c-a)) (r.initial_eq h z)).trans (hh' z)).symm
    rw [hh₀]
    exact ht
  have hg : Integrable (fun z => (g z)^2) μ := by
    have hu : MemLp g 2 μ := by
      have hh₀ : ((fun z => f z+g z)-f) = g := by
        funext z
        exact add_sub_cancel_left (f z) (g z)
      exact hh₀ ▸ hs.sub hf
    exact hu.integrable_sq
  refine ⟨c-a,ρ,hρ,?_⟩
  rw [he]
  simp_rw [hh']
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl) hh
  have hi : (∫ z, (f z+g z)^2 ∂μ) ≤ ∫ z, 2*f z^2+2*g z^2 ∂μ := by
    refine integral_mono hs.integrable_sq ((h₁.const_mul _).add (hg.const_mul _)) ?_
    intro z
    change (f z+g z)^2 ≤ 2*f z^2+2*g z^2
    nlinarith only [sq_nonneg (f z-g z)]
  rw [integral_add (h₁.const_mul _) (hg.const_mul _),integral_const_mul,
    integral_const_mul] at hi
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ zero_le_two) le_rfl)

structure Checks (h : v.p.Origin W φ L B) (A H : ℝ) : Prop where
  start : r.First h H
  jumps : ∀ j, ∀ hj : j < r.k, Change (law P : Measure (Space Ω))
    (r.X j (r.logRadius (j+1))) (r.inserted h hj) (H/v.p.i.length)
  smooth : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Pairings (law P : Measure (Space Ω)) (r.field j x) v.p.a x A
      (r.profile j x) (r.allowance H x)

theorem Checks.inputs {r : v.Retained} {h : v.p.Origin W φ L B} {A H : ℝ}
    (d : r.Checks h A H) : r.Inputs h A H := by
  refine ⟨r.first_square h d.start,d.jumps,?_⟩
  intro j hj x hx
  have hu := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  have hb := r.bound_field h.regular hj hc hu hx
  obtain ⟨hn,_⟩ := (Filter.Eventually.of_forall (f := ae (law P : Measure (Space Ω))) (fun _ => trivial)).exists
  exact ⟨_,_,(d.smooth j hj x hx).slots (r.measurable_field h.regular hj hx _)
    ((norm_nonneg _).trans (hb hn)) hb⟩

end Visit.Retained

theorem MassData.of_checks (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (K : ℝ) (p : ℕ)
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (step n).Checks (h n) (coefficient (G n)) (Mass.rate K p (length b n)/length b n)) :
    MassData step := by
  refine MassData.of_inputs step h hl hG K p ?_
  filter_upwards [hc] with n hn
  exact ⟨hn.1,hn.2.inputs⟩

end Critical.Shield.Alarm
