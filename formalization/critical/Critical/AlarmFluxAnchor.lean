import Critical.AlarmFluxWindow
import Critical.AlarmTestingJoint
import FixedMass.RareWeightedPhysicalProbes

/-! The two schedules corresponding to the raw and retained starts.
Every fixed delay uses the same translated input at both ends of a
nonlinear telescope, once the expanding period contains its support. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux


theorem cut_small (hl : Tendsto (length v) atTop atTop) :
    Tendsto (fun n => (v n).cut/(v n).time) atTop (𝓝 0) := by
  have hh := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hl).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  have ht : 0 < (v n).time := (v n).p.r.pos _
  change ((v n).p.i.length^(-20:ℝ))^2 = (v n).cut/(v n).time
  rw [Visit.cut,mul_pow,Real.sq_sqrt ht.le,mul_div_cancel_right₀ _ ht.ne']

theorem reached (t : Timing v) (hl : Tendsto (length v) atTop atTop)
    (step : ∀ n, (v n).Retained) (d : ℕ) :
    ∀ᶠ n in atTop, (step n).k ≤ (v n).j-d := by
  filter_upwards [(cut_small hl).eventually (gt_mem_nhds (half_pos (t.τ_pos d))),
    (t.converge d).eventually (lt_mem_nhds (half_lt_self (t.τ_pos d)))] with n h₁ h₂
  have hn := lt_trans h₁ h₂
  have ht : 0 < (v n).time := (v n).p.r.pos _
  have hx := (div_lt_div_iff_of_pos_right ht).mp hn
  by_contra! h
  exact not_lt.mpr (((v n).p.r.increasing (show (v n).j-d+1 ≤ (step n).k from h)
    ((step n).prior.trans (v n).inside.le)).trans (step n).start) hx

def early (t : Timing v) (a : RareWeightedProbeFamily) {α : ℝ} (ha : 0 < α)
    (hα : α ≤ 1/4) : Schedule v where
  timing := t
  a := a
  α := α
  pos := ha
  small := hα
  spent _ := 0
  vanishes := tendsto_const_nhds

def late (t : Timing v) (a : RareWeightedProbeFamily) {α : ℝ} (ha : 0 < α)
    (hα : α ≤ 1/4) (hl : Tendsto (length v) atTop atTop) : Schedule v where
  timing := t
  a := a
  α := α
  pos := ha
  small := hα
  spent n := α*(v n).cut/(v n).time
  vanishes := by simpa only [mul_zero,mul_div_assoc] using (cut_small hl).const_mul α

def vector (b : Visit (law P : Measure (Space Ω)) scope) (n : ℕ)
    (e : Endpoint) {s : ℝ} (hs : 0 ≤ s) :=
  torusTranslationIsometry b.site.z (((b.radius⁻¹:ℝ):ℂ) •
    torusFourierHeat s hs (unitCoarseTestL2 (e.window b.radius_pos n)))

theorem inputs (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (r : Schedule v)
    {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (he : ∀ n, r.spent n = s n/(v n).time)
    (d R i : ℕ) :
    ∀ᶠ n in atTop, ∀ ω : Space Ω, input (v n) d r.pos ω (r.a.asLp R i) =
      vector (v n) n (r.endpoint d R i) (hs n) := by
  have hp := Visit.period hl (fun n => (hr n).high)
  filter_upwards [eventually_compactSupport_subset_rareCenteredOpenCell hp (r.a.compact R i),
    r.width_ok d] with n hn hw
  intro ω
  apply endpoint (v n) d ω (r.endpoint d R i) n hn r.pos (hs n)
  have ht : 0 < (v n).time := (v n).p.r.pos _
  change _ = _ + _ * r.width d n
  rw [hw,Schedule.balance,he]
  field_simp

theorem forward (hr : b.p.Origin W φ L B) (d : ℕ)
    {i : ℕ} (hi : i ≤ b.j-d) (hu : u ∈ Icc (tick b i) (tick b (i+1)))
    {α : ℝ} (ha : 0 < α) (ω : Space Ω) (f g : EuclideanRealL2) :
    let F := input b d ha ω f
    let G := input b d ha ω g
    ⟪b.observedAt d ha ω f,g⟫_ℝ = b.time * pair F G (field b i false u ω) +
      b.time * total b i (b.j-d) false u ω F G := by
  intro F G
  have hj : b.j-d ≤ b.j := Nat.sub_le _ _
  rw [observed hr d ha ω f g,chain hr hi hj hu,mul_sub,add_sub_cancel,pair_apply,
    ← symmetric hr hj ⟨ordered hj,le_rfl⟩ ω false,← real_pair,← real_pair,real_inner_comm]

end Flux
end Critical.Shield.Alarm

