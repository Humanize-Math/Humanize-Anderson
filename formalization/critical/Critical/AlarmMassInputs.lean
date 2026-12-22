import Critical.AlarmMassMedium

/-! Initial and mesh corrections, the third connected moment, the
two scalar heat edges and the projected mean suffice to determine
the moving constant-mode variance. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Modes Readout Seed Set Mass
open scoped FixedMass InnerProductSpace Topology

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained) (h : v.p.Origin W φ L B)

theorem start_left : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
  ⟨le_rfl, r.ordered 0 (Nat.zero_le _)⟩

def quadratic (h : v.p.Origin W φ L B) (z : Space Ω) : ℝ :=
  let p := r.medium h (Nat.zero_le r.k) r.start_left z
  (⟪p.U unitVector, p.step.R (p.U unitVector)⟫_ℂ).re

def clipping (p : Course (Space Ω) m) (z : Space Ω) : ℝ :=
  -(⟪unitVector,(p.pre 0).V z unitVector⟫_ℂ).re - linear p.i z

include h in
theorem initial_eq (z : Space Ω) :
    r.X 0 (r.logRadius 0) z - linear v.p.i z = clipping v.p z + r.quadratic h z := by
  let p := r.medium h (Nat.zero_le r.k) r.start_left z
  have he : p.U = (v.p.pre 0).V z := (r.medium_eq h (Nat.zero_le _) r.start_left z).1
  have hf : r.field 0 (r.logRadius 0) z = p.effective :=
    (r.medium_eq h (Nat.zero_le _) r.start_left z).2.symm
  change (⟪unitVector,r.field 0 (r.logRadius 0) z unitVector⟫_ℂ).re - linear v.p.i z =
    (-(⟪unitVector,(v.p.pre 0).V z unitVector⟫_ℂ).re - linear v.p.i z) +
      (⟪p.U unitVector,p.step.R (p.U unitVector)⟫_ℂ).re
  rw [← he,hf,Medium.effective,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,inner_add_right,
    inner_neg_right,p.symm,Complex.add_re,Complex.neg_re]
  ring

include h in
theorem initial {H : ℝ} (hh : Change (law P : Measure (Space Ω)) (linear v.p.i)
    (fun z => clipping v.p z + r.quadratic h z) H) :
    |r.profile 0 (r.logRadius 0) - v.p.i.strength^2/v.p.i.length| ≤ H := by
  obtain ⟨hi,hg⟩ := Mass.gaussian W v.p.i
  rw [← hg]
  exact hh.bound (r.x_square h (Nat.zero_le _) r.start_left) hi
    (.of_forall (r.initial_eq h))

def allowance (H : ℝ) (x : ℝ) := H/v.p.i.length + H * Real.exp (-(x-r.logRadius 0)) +
  H * Real.exp (-(r.logRadius (r.k+1)-x))

def Contractions (A H : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  ∃ i d : ℝ, Slots A (r.profile j x)
    (∫ z, r.X j x z ∂(law P : Measure (Space Ω))) (Mass.factor v.p.a x)
    (triple (law P : Measure (Space Ω)) (r.field j x) v.p.a x)
    i d (r.allowance H x)

include h in
theorem remainder {A H : ℝ} {j : ℕ} (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (hh : r.Contractions A H j x) :
    |r.residual A j x| ≤ r.allowance H x := by
  obtain ⟨i,d,hs⟩ := hh
  obtain ⟨u,w,_⟩ := r.mode_moments h hj hx
  have he := hs.residual
  rw [triple_eq _ _ _ _ (r.field_symm h hj hx)] at he
  rw [residual,u.split w hx (Mass.factor v.p.a x)]
  exact he

structure Inputs (h : v.p.Origin W φ L B) (A H : ℝ) : Prop where
  start : Change (law P : Measure (Space Ω)) (linear v.p.i)
    (fun z => clipping v.p z + r.quadratic h z) H
  jumps : ∀ j, ∀ hj : j < r.k, Change (law P : Measure (Space Ω))
    (r.X j (r.logRadius (j+1))) (r.inserted h hj) (H/v.p.i.length)
  smooth : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    r.Contractions A H j x

theorem Inputs.bounds {r : v.Retained} {h : v.p.Origin W φ L B} {A H : ℝ}
    (d : r.Inputs h A H) : r.Bounds A H :=
  ⟨r.initial h d.start,fun j hj => r.insertion h hj (d.jumps j hj),
    fun j hj x hx => r.remainder h hj hx (d.smooth j hj x hx)⟩

end Visit.Retained

theorem MassData.of_inputs (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1)) (K : ℝ) (p : ℕ)
    (hc : ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      (step n).Inputs (h n) (coefficient (G n)) (Mass.rate K p (length b n)/length b n)) :
    MassData step := by
  refine MassData.of_bounds step h hl hG K p ?_
  filter_upwards [hc] with n hn
  exact ⟨hn.1,hn.2.bounds⟩

end Critical.Shield.Alarm
