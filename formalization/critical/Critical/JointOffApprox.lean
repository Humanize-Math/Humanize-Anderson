import Critical.JointOffSelect

/-! Compact tests supported outside a shrinking ball do not see its rare
conditioning. A test obtained by an exponentially good approximation has
the same vanishing profile. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass Topology InnerProductSpace
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {L γ : ℕ → ℝ} {H : ℝ} {A E : ℕ → Set Z} {X : ℕ → Z → ℕ → ℝ}

def Exterior (μ : Measure Z) (L : ℕ → ℝ) (H : ℝ) (A : ℕ → Set Z)
    (X : ℕ → Z → ℕ → ℝ) : Prop :=
  ∀ j, ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ → Z → ℝ,
    Cheap μ L H (fun n => {z | ε < |X n z j - Y n z|}) ∧
    Cheap μ L 0 (fun n => {z | ε < |Y n z|}) ∧
    ∀ᶠ n in atTop, IndepSet (A n) {z | ε < |Y n z|} μ

namespace Occupied
variable (h : Occupied μ L γ H A E)
include h

theorem exterior (hx : Exterior μ L H A X) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    Small μ A E (fun n => {z | ε < |X n z j|}) := by
  obtain ⟨Y,hy,⟨c,hc,hc'⟩,hi⟩ := hx j _ (half_pos he)
  have ht : Small μ A E (fun n => {z | ε/2 < |Y n z|}) := by
    refine h.relative hc ?_
    filter_upwards [hc',hi] with n hn hi
    rw [Measure.real,hi.measure_inter_eq_mul,ENNReal.toReal_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hn measureReal_nonneg
  apply ((h.negligible hy).union ht).mono
  refine .of_forall fun n z hz => ?_
  simp only [Set.mem_union,Set.mem_setOf_eq] at hz ⊢
  by_contra! hfail
  linarith only [hz,hfail.1,hfail.2,abs_sub_abs_le_abs_sub (X n z j) (Y n z)]

theorem along (hx : Exterior μ L H A X) (F : ℕ → EuclideanRealL2)
    {bad : ℕ → ℕ → Set Z} (hb : ∀ k, Cheap μ L H (bad k)) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Z), Along F X bad ρ ω 0 ∧ ∀ n, ω n ∈ E (ρ n) := by
  let G (k n : ℕ) := bad k n ∪ {z | 1/((Nat.unpair k).2+1:ℝ) < |X n z (Nat.unpair k).1|}
  have ht (k : ℕ) : Small μ A E (G k) :=
    (h.negligible (hb k)).union (h.exterior hx _ (by positivity))
  obtain ⟨ρ,ω,hρ,hω,hg⟩ := h.choose ht
  refine ⟨ρ,ω,⟨hρ,by rw [norm_zero]; positivity,?_,?_⟩,hω⟩
  · intro j
    rw [inner_zero_right]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨l,hl⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)).exists
    filter_upwards [hg (Nat.pair j l)] with n hn
    simp only [G,Set.mem_union,Set.mem_setOf_eq,Nat.unpair_pair,not_or,not_lt] at hn
    rw [dist_zero_right,Real.norm_eq_abs]
    exact lt_of_le_of_lt hn.2 hl
  · exact fun j => (hg j).mono fun _ hn hh => hn (.inl hh)

end Occupied
end Critical.Shield.Alarm.OffBall
