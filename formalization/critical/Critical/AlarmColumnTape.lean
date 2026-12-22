import Critical.AlarmSplice
import Critical.AlarmColumnNear

/-! Independence of two complex observations of disjoint compact
regions of the physical tape, including the complete auxiliary history.
The second observation can consist of two points arbitrarily close
to each other. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method
open scoped FixedMass ComplexConjugate
local instance columnTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

theorem separated_two (hj : j < r.k) {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {A B U V : Set UnitTorus} (ha : IsCompact A) (hb : IsCompact B)
    (hu : ∀ x ∈ A, Metric.closedBall x (m.padding φ i r j) ⊆ U)
    (hv : ∀ x ∈ B, Metric.closedBall x (m.padding φ i r j) ⊆ V)
    (hd : Disjoint U V) (f : Tape j → X) (g : Tape j → Y)
    (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∀ u v : Tape j, (∀ b, ∀ x ∈ A, (u b x).re = (v b x).re) → f u = f v)
    (h₂ : ∀ u v : Tape j, (∀ b, ∀ x ∈ B, (u b x).re = (v b x).re) → g u = g v) :
    IndepFun (fun z => f (m.data W φ i r j z)) (fun z => g (m.data W φ i r j z)) (supply P) := by
  classical
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S T hS hT
  let D : Bool → Set UnitTorus := fun a => if a then A else B
  let L : Bool → Set UnitTorus := fun a => if a then U else V
  let F : Bool → Tape j → ℝ := fun a => if a then
      (f ⁻¹' S).indicator (fun _ => 1) else (g ⁻¹' T).indicator (fun _ => 1)
  have he := separated_groups W φ i m r j hj D L
    (by rintro (_|_); exact hb; exact ha)
    (by rintro (_|_); exact hv; exact hu)
    (by rintro (_|_) (_|_) h; exact (h rfl).elim; exact hd.symm; exact hd; exact (h rfl).elim)
    F (by
      rintro (_|_)
      · exact measurable_const.indicator (hg hT)
      · exact measurable_const.indicator (hf hS))
    (by
      rintro (_|_) u v hh
      · simp only [F,Bool.false_eq_true,if_false,indicator,mem_preimage,h₂ u v hh]
      · simp only [F,if_true,indicator,mem_preimage,h₁ u v hh])
  have hi := he.indepFun (show true ≠ false by decide)
  have he₁ : (fun z => F true (m.data W φ i r j z)) ⁻¹' {(1:ℝ)} =
      (fun z => f (m.data W φ i r j z)) ⁻¹' S := by
    ext z
    by_cases hz : f (m.data W φ i r j z) ∈ S <;> simp [F,indicator,hz]
  have he₂ : (fun z => F false (m.data W φ i r j z)) ⁻¹' {(1:ℝ)} =
      (fun z => g (m.data W φ i r j z)) ⁻¹' T := by
    ext z
    by_cases hz : g (m.data W φ i r j z) ∈ T <;> simp [F,indicator,hz]
  rw [← he₁,← he₂]
  exact hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _)

theorem isolated_reads (hj : j < r.k) (p q u : UnitTorus)
    {R ρ D : ℝ} (hρ : 0 < ρ) (hd : R+ρ+m.padding φ i r j ≤ D)
    (hpq : D+D < dist p q) (hpu : D+D < dist p u)
    (f : UnitTorus → Tape j → ℂ) (hf : ∀ y, Measurable (f y)) :
    let read := fun y z => f y (splice y R ρ (m.data W φ i r j z))
    IndepFun (read p) (fun z => (read q z,read u z)) (supply P) := by
  intro read
  let A (y : UnitTorus) := Metric.closedBall y (R+ρ)
  let B (y : UnitTorus) := Metric.closedBall y D
  let F (y : UnitTorus) := f y ∘ splice y R ρ
  have hm (y) : Measurable (F y) := (hf y).comp (measurable_splice _ _ _)
  have he (y) : ∀ x ∈ A y, Metric.closedBall x (m.padding φ i r j) ⊆ B y := by
    intro x hx z hz
    exact Metric.mem_closedBall.mpr ((dist_triangle z x y).trans
      ((add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_closedBall.mp hx)).trans
        ((add_comm _ _).le.trans hd)))
  have ht (y) (h : D+D < dist p y) : Disjoint (B p) (B y) := by
    refine Set.disjoint_left.mpr fun z hz hy => ?_
    exact not_le_of_gt h ((dist_triangle p z y).trans
      (add_le_add ((dist_comm _ _).le.trans (Metric.mem_closedBall.mp hz)) (Metric.mem_closedBall.mp hy)))
  have hc (y) : IsCompact (A y) := Metric.isClosed_closedBall.isCompact
  refine separated_two W φ i m r j hj (hc p) ((hc q).union (hc u)) (he p)
    (U := B p) (V := B q ∪ B u) ?_ (disjoint_union_right.mpr ⟨ht q hpq,ht u hpu⟩)
    (F p) (fun z => (F q z,F u z)) (hm p) ((hm q).prodMk (hm u)) ?_ ?_
  · rintro x (hx|hx)
    · exact (he _ _ hx).trans subset_union_left
    · exact (he _ _ hx).trans subset_union_right
  · intro y z h
    exact congrArg (f p) (splice_congr hρ h)
  · intro y z h
    exact Prod.ext (congrArg (f q) (splice_congr hρ (fun a x hx => h a x (.inl hx))))
      (congrArg (f u) (splice_congr hρ (fun a x hx => h a x (.inr hx))))

end Critical.Shield.Alarm.Mass
