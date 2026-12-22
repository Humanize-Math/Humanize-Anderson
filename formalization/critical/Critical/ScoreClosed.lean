import Critical.ScoreOpen

/-! Upper bounds for strict failure probabilities survive approach
to either end of a parameter cell. This uses outer measure and does
not need measurability of the existential quantifier over centers. -/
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

namespace Room

private theorem outer {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {F : Set Z} (G : ℕ → Set Z) {T : ℝ} (hT : 0 ≤ T) (hg : ∀ i, μ.real (G i) ≤ T)
    (h : ∀ᵐ z ∂μ, z ∈ F → ∀ᶠ i in atTop, z ∈ G i) : μ.real F ≤ T := by
  let U (i : ℕ) := {z | ∀ k ≥ i, z ∈ G k}
  have hm : Monotone U := fun _ _ hi _ hz k hk => hz k (hi.trans hk)
  have he : μ F ≤ μ (⋃ i, U i) := by
    refine measure_mono_ae ?_
    filter_upwards [h] with z hz hF
    exact mem_iUnion.mpr (eventually_atTop.mp (hz hF))
  rw [hm.measure_iUnion] at he
  refine ENNReal.toReal_le_of_le_ofReal hT (he.trans (iSup_le fun i => ?_))
  refine (measure_mono (show U i ⊆ G i from fun _ hz => hz i le_rfl)).trans ?_
  rw [← ofReal_measureReal (measure_ne_top μ (G i))]
  exact ENNReal.ofReal_le_ofReal (hg i)

theorem exclusion_limit (h : s.Room w) {k : ℕ} (hk : k ≤ s.grid.k) {X : ℝ}
    (hf : ∃ᶠ u in 𝓝 w, ∃ g : s.Room u, g.Exclusion k X) : h.Exclusion k X := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose g he using hg
  intro j hj i
  refine outer (fun n => (g n).localFailure j i) (Real.exp_pos _).le
    (fun n => he n j hj i) ?_
  filter_upwards [h.source_limit g hb] with z hz hf
  obtain ⟨x,hx,hf⟩ := hf
  filter_upwards [h.open_failure g (hj.trans_le hk) hb hz hf] with n hn
  exact ⟨x,hx,hn⟩

theorem excluded_near (h : s.Room w) {X : ℝ} (S : Input → ℕ → Prop)
    (hs : ∀ᶠ u in 𝓝 w, ∀ k ≤ s.grid.k, S u k → ∃ g : s.Room u, g.Exclusion k X) :
    ∀ᶠ u in 𝓝 w, ∀ k ≤ s.grid.k, S u k → h.Exclusion k X := by
  have hh (i : Fin (s.grid.k+1)) :
      ∀ᶠ u in 𝓝 w, S u i → h.Exclusion i X := by
    by_cases hm : ∃ᶠ u in 𝓝 w, S u i
    · have hp := Nat.le_of_lt_succ i.isLt
      have hf := (hm.and_eventually hs).mono fun u hu => hu.2 i hp hu.1
      exact .of_forall fun _ _ => h.exclusion_limit hp hf
    exact (not_frequently.mp hm).mono fun _ hn hu => (hn hu).elim
  filter_upwards [eventually_all.mpr hh] with u hu k hk
  exact hu ⟨k,Nat.lt_succ.mpr hk⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
