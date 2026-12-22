import Critical.ContactClusterGroups

/-! Two families of complex readings on disjoint balls. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm Set Function
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)


def SpatialSplit {Z : Type} [MeasurableSpace Z] {j : ℕ} (Q : Measure Z)
    (T : Z → Tape j) (d : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (L : Finset I) (x : I → UnitTorus) {R : ℝ}, 0 < R → d ≤ R →
  (∀ a ∈ L, ∀ b ∉ L, 8*R ≤ dist (x a) (x b)) →
  ∀ F : I → Tape j → ℂ, (∀ a, Measurable (F a)) →
  IndepFun (fun ω (a : L) => F a.1 (Alarm.splice (x a.1) R R (T ω)))
    (fun ω (b : {b // b ∉ L}) => F b.1 (Alarm.splice (x b.1) R R (T ω))) Q

theorem spatial_split (hj : j < r.k) :
    SpatialSplit (Seed.product P : Measure (ℕ → Ω)) (m.restoredTape W φ i r j)
      (m.padding φ i r j) := by
  classical
  intro I _ L x R hr hp hd F hf
  let A (J : Set I) := ⋃ a : J, Metric.closedBall (x a.1) (R+R)
  let U (J : Set I) := ⋃ a : J, Metric.closedBall (x a.1) (3*R)
  let H (J : Set I) (z : Tape j) := fun a : J => F a.1 (Alarm.splice (x a.1) R R z)
  have hc (J : Set I) : IsCompact (A J) :=
    isCompact_iUnion fun _ => Metric.isClosed_closedBall.isCompact
  have ha (J : Set I) : ∀ u ∈ A J, Metric.closedBall u (m.padding φ i r j) ⊆ U J := by
    intro u hu z hz
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu
    refine Set.mem_iUnion.mpr ⟨a,Metric.mem_closedBall.mpr ?_⟩
    exact (dist_triangle z u _).trans ((add_le_add (Metric.mem_closedBall.mp hz)
      (Metric.mem_closedBall.mp ha)).trans (by linarith only [hp]))
  have hm (J : Set I) : Measurable (H J) :=
    measurable_pi_lambda _ fun a => (hf _).comp (Alarm.measurable_splice _ _ _)
  have he (J : Set I) (v z : Tape j)
      (h : ∀ l, ∀ x ∈ A J, (v l x).re = (z l x).re) : H J v = H J z := by
    funext a
    exact congrArg (F a.1) (splice_congr hr (u := v) (v := z) (R := R)
      (y := x a.1) fun l t ht => h l t (Set.mem_iUnion.mpr ⟨a,ht⟩))
  let J := (L : Set I)
  have hs : Disjoint (U J) (U Jᶜ) := by
    refine Set.disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp ht
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hu
    have hh := hd a.1 a.2 b.1 b.2
    have hl := Metric.mem_closedBall.mp ha
    rw [dist_comm] at hl
    linarith only [hr,hl,Metric.mem_closedBall.mp hb,hh,dist_triangle (x a.1) t (x b.1)]
  exact m.split_tape W φ i r j hj (hc J) (hc Jᶜ) (ha J) (ha Jᶜ) hs (hm J) (hm Jᶜ)
    (he J) (he Jᶜ)

end Critical.Shield.Method
