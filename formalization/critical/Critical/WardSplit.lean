import Critical.LoopNoise

/-! Complexification of Gaussian integration by parts by linearity
in one labelled position. The label set need not index distinct
random variables. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Ward
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type} [DecidableEq J] {s : Finset J} {j : J}
  {F G H : J → Ω → ℂ} {A B D : Ω → ℂ}

def slots (F : J → Ω → ℂ) (s : Finset J) (ω : Ω) := ∏ l ∈ s, F l ω

def tested (A : Ω → ℂ) (F : J → Ω → ℂ) (s : Finset J) (ω : Ω) := A ω * slots F s ω

def mix (A B : Ω → ℂ) (ω : Ω) := A ω + Complex.I * B ω

structure Split (j : J) (F G H : J → Ω → ℂ) : Prop where
  here : H j = mix (F j) (G j)
  away : ∀ l, l ≠ j → H l = F l ∧ H l = G l

omit [MeasurableSpace Ω] [DecidableEq J] in
theorem Split.miss (h : Split j F G H) (hj : j ∉ s) :
    slots H s = slots F s ∧ slots H s = slots G s := by
  have hh (l) (hl : l ∈ s) := h.away l (fun h => hj (h ▸ hl))
  exact ⟨funext fun x => Finset.prod_congr rfl fun l hl => congrFun (hh l hl).1 x,
    funext fun x => Finset.prod_congr rfl fun l hl => congrFun (hh l hl).2 x⟩

omit [MeasurableSpace Ω] [DecidableEq J] in
theorem Split.hit (h : Split j F G H) (hj : j ∈ s) :
    slots H s = mix (slots F s) (slots G s) := by
  classical
  obtain ⟨hf,hg⟩ := h.miss (Finset.not_mem_erase j s)
  have he (Y : J → Ω → ℂ) (x : Ω) :
      slots Y s x = Y j x * slots Y (s.erase j) x :=
    (Finset.mul_prod_erase _ (fun i => Y i x) hj).symm
  ext x : 1
  rw [mix,he,he,he,h.here,← hf,← hg,mix]
  ring

omit [MeasurableSpace Ω] [DecidableEq J] in
theorem Split.tested (h : Split j F G H) (hj : j ∈ s) (A : Ω → ℂ) :
    Ward.tested A H s = mix (Ward.tested A F s) (Ward.tested A G s) := by
  ext x : 1
  simp only [Ward.tested,h.hit hj,mix]
  ring

theorem mix_integral (ha : Integrable A μ) (hb : Integrable B μ) :
    Integrable (mix A B) μ ∧ (∫ x, mix A B x ∂μ) =
      (∫ x, A x ∂μ) + Complex.I * (∫ x, B x ∂μ) := by
  refine ⟨ha.add (hb.const_mul _),?_⟩
  rw [show mix A B = fun x => A x + Complex.I * B x from rfl,
    integral_add ha (hb.const_mul _),integral_const_mul]

end Critical.Trajectory.FirstContact.Outer.Ward
