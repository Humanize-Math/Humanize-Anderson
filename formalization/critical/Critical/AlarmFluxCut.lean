import Critical.AlarmFluxAnchor

/-! The retained statistic at the selected centre has exactly the
same left and right vectors as the pre-change observation. Only the
retained statistic is centered here. -/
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


theorem input_indep (b : Visit (law P : Measure (Space Ω)) scope) (d : ℕ)
    {α : ℝ} (ha : 0 < α) (ω ω' : Space Ω) (f : EuclideanRealL2) :
    input b d ha ω f = input b d ha ω' f := rfl

theorem tested (hr : b.p.Origin W φ L B) (d : ℕ) {α : ℝ} (ha : 0 < α)
    (ω : Space Ω) (f g : EuclideanRealL2) :
    ⟪b.observedAt d ha ω f,g⟫_ℝ = b.time * pair (input b d ha ω f)
      (input b d ha ω g) (b.effAt d ω) := by
  have hj : b.j-d ≤ b.j := Nat.sub_le _ _
  rw [observed hr d ha ω f g,← final_field hr d ω,pair_apply,
    ← symmetric hr hj ⟨ordered hj,le_rfl⟩ ω false,← real_pair,← real_pair,real_inner_comm]

theorem cut_difference (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (step : ∀ n, (v n).Retained)
    (t : Timing v) (a : RareWeightedProbeFamily) {α : ℝ} (ha : 0 < α)
    (hα : α ≤ 1/4) (d R Q i k : ℕ) :
    let r := late t a ha hα hl
    ∀ᶠ n in atTop, ∀ ω : Space Ω,
      let F := input (v n) d ha ω (a.asLp R i)
      let G := input (v n) d ha ω (a.asLp Q k)
      difference v a ha (r.cutReading step) (d,R,Q,i,k) n ω =
        (v n).time * pair F G ((v n).effAt d ω) -
          centeredKernelStatistic (law P : Measure (Space Ω))
            (fun z => (v n).time * pair F G ((step n).effective z)) ω := by
  intro r
  let hs (n : ℕ) : 0 ≤ α*(v n).cut := (mul_pos ha (v n).positive).le
  filter_upwards [inputs hr hl r hs (fun _ => rfl) d R i,
    inputs hr hl r hs (fun _ => rfl) d Q k] with n hF hG
  intro ω F G
  let T := torusTranslationIsometry (v n).site.z
  let Y := r.signs step (Faults.empty v 0)
  have he : Y.f (index (d,R,Q,i,k)) = r.endpoint d R i := by
    change r.left _ = _
    rw [Schedule.left,fromIndex_index]
  have hg : Y.g (index (d,R,Q,i,k)) = r.endpoint d Q k := by
    change r.right _ = _
    rw [Schedule.right,fromIndex_index]
  have h₁ : T (Y.F n (index (d,R,Q,i,k))) = F := by
    rw [Signs.F,he]
    exact (hF ω).symm
  have h₂ : T (Y.G n (index (d,R,Q,i,k))) = G := by
    rw [Signs.G,hg]
    exact (hG ω).symm
  change ⟪(v n).observedAt d ha ω (a.asLp R i),a.asLp Q k⟫_ℝ -
    (step n).centered (T (Y.F n (index (d,R,Q,i,k)))) (T (Y.G n (index (d,R,Q,i,k)))) ω = _
  rw [tested (hr n),h₁,h₂]
  rfl

end Flux
end Critical.Shield.Alarm

