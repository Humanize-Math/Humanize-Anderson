import Critical.AnnulusFrozenRaw

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenTransformInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {Δ : Type} [MeasurableSpace Δ] {ξ : Measure Δ}
    [IsProbabilityMeasure ξ] {F G : Tape → ℝ}

structure Transform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (ξ : Measure Δ) where
  act : Tape × Δ → Tape
  law : MeasurePreserving act ((tapeLaw W).prod ξ) (tapeLaw W)
  localize : ∀ {U : Set UnitTorus} {x y : Tape}, Agrees U x y →
    ∀ d, Agrees U (act (x,d)) (act (y,d))

namespace Transform

variable (T : Transform W ξ)

def smooth (F : Tape → ℝ) (x : Tape) := root ξ (fun d => F (T.act (x,d)))

omit [IsProbabilityMeasure ξ] in
theorem smooth_nn (F : Tape → ℝ) (x : Tape) : 0 ≤ T.smooth F x := root_nn _

theorem smooth_meas (hf : Measurable F) : Measurable (T.smooth F) :=
  root_meas (Z := fun x d => F (T.act (x,d))) (hf.comp T.law.measurable)

theorem smooth_family {Λ : Type} [MeasurableSpace Λ] {Y : Λ → Tape → ℝ}
    (hy : Measurable (Function.uncurry Y)) :
    Measurable (Function.uncurry (fun t => T.smooth (Y t))) := by
  refine root_meas (Z := fun x : Λ × Tape => fun d => Y x.1 (T.act (x.2,d))) ?_
  exact hy.comp ((measurable_fst.comp measurable_fst).prodMk (T.law.measurable.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

omit [IsProbabilityMeasure ξ] in
theorem smooth_local {U : Set UnitTorus} (h : Localized U F) :
    Localized U (T.smooth F) := by
  intro x y he
  exact congrArg (root ξ) (funext fun d => h _ _ (T.localize he d))

set_option maxHeartbeats 370000 in
theorem smooth_bound (hp : p ≠ 0) (h : Bound (tapeLaw W) (2*p) F B) :
    Bound (tapeLaw W) (2*p) (T.smooth F) B :=
  root_contract (μ := tapeLaw W) (ξ := ξ) (F := fun z => F (T.act z)) hp (h.lift T.act T.law)

theorem major (hp : p ≠ 0) (h : RawMajor W ρ (2*p) F a b r) :
    RawMajor W ρ (2*p) (T.smooth F) a b r := by
  have hn := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp
  have h₂ : 2 ≤ 2*p := by omega
  have hm := ((h.bound hn).limit h₂).lift T.act T.law
  obtain ⟨hf,ha,Λ,m,π,Z,R,hr,hZ,hz,hl,h₁,hb,hR,he⟩ := h
  letI : MeasurableSpace Λ := m
  refine ⟨T.smooth_meas hf,ha,Λ,m,π,fun t => T.smooth (Z t),T.smooth R,
    T.smooth_meas hr, T.smooth_family hZ,fun t => T.smooth_nn _,
    fun t => (hl t).imp fun _ h => T.smooth_local h,
    fun t => T.smooth_bound hp (h₁ t),fun t => T.smooth_bound hn (hb t),
    T.smooth_bound hp hR,?_⟩
  let Y (t : Λ) (z : Tape × Δ) := Z t (T.act z)
  have hy : Measurable (Function.uncurry Y) :=
    hZ.comp (measurable_fst.prodMk (T.law.measurable.comp measurable_snd))
  have hk := Bound.sections (F := fun u : (Tape × Δ) × Λ => Y u.2 u.1)
    (ρ := (π : Measure Λ)) (μ := (tapeLaw W).prod ξ) hn ha
    (hy.comp measurable_swap).aestronglyMeasurable (fun t => (h₁ t).lift T.act T.law)
  have hu := root_joint (X := F ∘ T.act) (R := R ∘ T.act) (Y := Y) (ξ := ξ)
    (π := (π : Measure Λ)) (μ := tapeLaw W)
    (hf.comp T.law.measurable) (hm.mem.integrable_norm_pow (by decide))
    (hr.comp T.law.measurable) (((hR.limit h₂).lift T.act T.law).mem.integrable_norm_pow (by decide))
    hy (fun t _ => hz t _) ((hk.limit h₂).mem.integrable_norm_pow (by decide))
    (T.law.quasiMeasurePreserving.ae he)
  filter_upwards [hu] with z h
  rw [Real.norm_of_nonneg (T.smooth_nn F z),Real.norm_of_nonneg (T.smooth_nn R z)]
  exact h

end Transform
end Pieces
end Critical.Tangent.Even
