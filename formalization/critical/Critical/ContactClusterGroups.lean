import Critical.AlarmSplice
import Critical.ContactQuarterLocal
import FixedMass.CumulantIndependentSplit

/-! Independence for arbitrary measurable readings in disjoint
enlarged regions of the restored tape. -/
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

def restoredTape := m.data W φ i r j ∘ restore W

theorem restoredTape_meas : Measurable (m.restoredTape W φ i r j) :=
  (m.data_measurable W φ i r j).comp (restore_measurable W)

theorem split_tape (hj : j < r.k) {A B U V : Set UnitTorus}
    (ha : IsCompact A) (hb : IsCompact B)
    (hu : ∀ x ∈ A, Metric.closedBall x (m.padding φ i r j) ⊆ U)
    (hv : ∀ x ∈ B, Metric.closedBall x (m.padding φ i r j) ⊆ V)
    (hd : Disjoint U V) {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {F : Tape j → X} {G : Tape j → Y} (hf : Measurable F) (hg : Measurable G)
    (hl : ∀ u v : Tape j, (∀ l, ∀ x ∈ A, (u l x).re = (v l x).re) → F u = F v)
    (hr : ∀ u v : Tape j, (∀ l, ∀ x ∈ B, (u l x).re = (v l x).re) → G u = G v) :
    IndepFun (F ∘ m.restoredTape W φ i r j) (G ∘ m.restoredTape W φ i r j)
      (Seed.product P : Measure (ℕ → Ω)) := by
  classical
  let T := m.restoredTape W φ i r j
  let Q := (Seed.product P : Measure (ℕ → Ω))
  let D := m.data W φ i r j
  have he {S : Set (Tape j)} (hs : MeasurableSet S) :
      Q (T ⁻¹' S) = supply P (D ⁻¹' S) := by
    rw [← Measure.map_apply (m.restoredTape_meas W φ i r j) hs,
      show Q.map T = (supply P).map D from m.restore_law W φ i r j,
      Measure.map_apply (m.data_measurable W φ i r j) hs]
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro f g h₁ h₂
  let a := F ⁻¹' f
  let b := G ⁻¹' g
  have h₃ : MeasurableSet a := hf h₁
  have h₄ : MeasurableSet b := hg h₂
  let S : Bool → Set UnitTorus := fun t => if t then A else B
  let R : Bool → Set UnitTorus := fun t => if t then U else V
  let Z : Bool → Tape j → ℝ := fun t =>
    if t then a.indicator (fun _ => 1) else b.indicator (fun _ => 1)
  have ht := separated_groups W φ i m r j hj S R (by rintro (_|_); exact hb; exact ha)
    (by rintro (_|_); exact hv; exact hu)
    (by rintro (_|_) (_|_) h <;> first | exact (h rfl).elim | exact hd | exact hd.symm) Z
    (by
      rintro (_|_)
      · exact measurable_const.indicator h₄
      · exact measurable_const.indicator h₃)
    (by
      rintro (_|_) u v h
      · simp only [Z,Bool.false_eq_true,if_false,indicator,a,b,mem_preimage,hr u v h]
      · simp only [Z,if_true,indicator,a,b,mem_preimage,hl u v h])
  have hi := (ht.indepFun (show true ≠ false by decide)).measure_inter_preimage_eq_mul
    {1} {1} (measurableSet_singleton _) (measurableSet_singleton _)
  have h₅ : (fun z => Z true (D z)) ⁻¹' {1} = D ⁻¹' a := by
    ext z
    by_cases h : D z ∈ a <;> simp [Z,h]
  have h₆ : (fun z => Z false (D z)) ⁻¹' {1} = D ⁻¹' b := by
    ext z
    by_cases h : D z ∈ b <;> simp [Z,h]
  change Q (T ⁻¹' (a ∩ b)) = Q (T ⁻¹' a)*Q (T ⁻¹' b)
  rw [he (h₃.inter h₄),he h₃,he h₄,preimage_inter]
  rw [← h₅,← h₆]
  exact hi

end Critical.Shield.Method
