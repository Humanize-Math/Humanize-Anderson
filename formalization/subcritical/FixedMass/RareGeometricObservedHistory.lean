import FixedMass.RareMarkedPhysicalHistory
import FixedMass.PhysicalGeometricRareScales

/-! The selected geometric observations and the screened increments are
read from one original noise realization and one candidate schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem physicalGeometric_observed_history_of_selected_steps
    {Ω : Type*} [MeasurableSpace Ω] {m : ℝ} (hm : 0 < m)
    (N head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
    (q : ∀ n, Fin (N n) → ScreeningRadius) (U : ℕ → ScreeningPotentialSection Ω)
    (p : ∀ n, Ω × (Fin (N n) → UnitTorusCandidate))
    (step : ℕ → ∀ n, Fin (N n))
    (hStep : ∀ j, ∀ᶠ n in atTop, head n-j = (step j n).val+1 ∧ head n-(j+1) = (step j n).val) :
    let hPrefix (j n : ℕ) : head n-j ≤ N n := (Nat.sub_le _ _).trans (hHead n)
    let O (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hPrefix j n)
    let S (j n : ℕ) := (O j n).reindex (fun _ : Unit => p n) measurable_const
    let qStep (j n : ℕ) := physicalStagePrefix (q n) (step j n)
    let pStep (j n : ℕ) := screeningPrefixView (step j n).isLt (p n)
    let A (j n : ℕ) := (S j n).operator ()
    (∀ j n x, (S j n).value ((),x) = (O j n).value (p n,x)) ∧
    (∀ j n, A j n = (O j n).operator (p n)) ∧
    (∀ b j n x, (S b n).value ((),x) ≤ (S (b+j) n).value ((),x)) ∧
    ∀ j, ∀ᶠ n in atTop, A (j+1) n-A j n =
      (physicalScreeningLastJumpSection m hm (U n) (qStep j n)).operator (pStep j n) := by
  intro hPrefix O S qStep pStep A
  have hValue (j n : ℕ) (x : UnitTorus) : (S j n).value ((),x) = (O j n).value (p n,x) := rfl
  have hA (j n : ℕ) : A j n = (O j n).operator (p n) :=
    (O j n).operator_reindex (fun _ : Unit => p n) measurable_const ()
  refine ⟨hValue,hA,?_,?_⟩
  · intro b j n x
    rw [hValue,hValue]
    exact physicalScreeningOnSchedulePrefix_value_antitone m hm (U n) (q n)
      (Nat.sub_le_sub_left (Nat.le_add_right b j) (head n)) (hPrefix b n) (p n) x
  · intro j
    filter_upwards [hStep j] with n hn
    have hCong {a b : ℕ} (ha : a ≤ N n) (hb : b ≤ N n) (h : a = b) :
        physicalScreeningOnSchedulePrefix m hm (U n) (q n) ha =
          physicalScreeningOnSchedulePrefix m hm (U n) (q n) hb := by
      subst b
      rfl
    have hPre : O (j+1) n = physicalScreeningOnSchedulePrefix m hm (U n) (q n)
        (Nat.le_of_lt (step j n).isLt) := hCong (hPrefix (j+1) n) (Nat.le_of_lt (step j n).isLt) hn.2
    have hPost : O j n = physicalScreeningOnSchedulePrefix m hm (U n) (q n) (step j n).isLt :=
      hCong (hPrefix j n) (step j n).isLt hn.1
    rw [hA,hA,hPre,hPost]
    exact physicalScreeningOnSchedulePrefix_operator_sub_next m hm (U n) (q n) (step j n) (p n)

end FixedMass
