import Critical.JointSmall

/-! Locality of a whole list of earlier majorants on a single input
array. Joint independence from a later event uses the union of the
earlier regions, which need not be connected. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (b : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

def localized (j : ℕ) (A : Set UnitTorus) (E : Set (Space Ω)) :=
  ∃ S : Set (Tape j), MeasurableSet S ∧ E = m.data W φ i b j ⁻¹' S ∧
    ∀ u v : Tape j, (∀ l, ∀ z ∈ A, (u l z).re = (v l z).re) → u ∈ S → v ∈ S

theorem localized_major {l j : ℕ} (hj : l ≤ j) {x : UnitTorus} {R : ℝ}
    (hR : 0 < R) {A : Set UnitTorus} (hA : testing (2*R) x ⊆ A) :
    m.localized W φ i b j A (m.major W φ i b B c d a hn l x R) := by
  let view (u : Tape j) : Tape l := fun z => u (Fin.castLE (Nat.add_le_add_right hj 2) z)
  have hm : Measurable view := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  refine ⟨view ⁻¹' m.upper i b B c d a hn l x R,
    (m.upper_measurable i b B c d a hn l x R).preimage hm,rfl,?_⟩
  intro u v huv hu
  have he : parts (testing (2*R) x) (view u) = parts (testing (2*R) x) (view v) := by
    funext l
    exact ContinuousMap.ext fun z => huv _ z.val (hA z.property)
  change 0 < (volume : Measure UnitTorus) (m.hit i b B c d a hn l x
    (completeAt l x R (view v)))
  rw [← completeAt_local l x hR _ _ he]
  exact hu

theorem localized_inter {j : ℕ} {A : Set UnitTorus} {E : ℕ → Set (Space Ω)} {t : Finset ℕ}
    (h : ∀ l ∈ t, m.localized W φ i b j A (E l)) :
    m.localized W φ i b j A (Cloud.simultaneous E t) := by
  choose S hs he hl using fun l : t => h l.val l.property
  refine ⟨⋂ l : t, S l,MeasurableSet.iInter hs,?_,?_⟩
  · ext z
    constructor
    · intro hz
      refine Set.mem_iInter.mpr fun l => ?_
      have h' := Set.mem_iInter₂.mp hz l.val l.property
      rw [he l] at h'
      exact h'
    intro hz
    refine Set.mem_iInter₂.mpr fun l hlt => ?_
    have h' := Set.mem_iInter.mp hz (⟨l,hlt⟩ : t)
    exact (he ⟨l,hlt⟩).symm ▸ h'
  intro u v huv hu
  exact Set.mem_iInter.mpr fun l => hl l u v huv (Set.mem_iInter.mp hu l)

theorem localized_indep {j : ℕ} (hj : j < b.k) {A C U V : Set UnitTorus}
    (ha : IsCompact A) (hc : IsCompact C)
    (hu : ∀ x ∈ A, Metric.closedBall x (m.padding φ i b j) ⊆ U)
    (hv : ∀ x ∈ C, Metric.closedBall x (m.padding φ i b j) ⊆ V)
    (hd : Disjoint U V) {E F : Set (Space Ω)}
    (he : m.localized W φ i b j A E) (hf : m.localized W φ i b j C F) :
    IndepSet E F (supply P) := by
  obtain ⟨S,hs,rfl,hs'⟩ := he
  obtain ⟨T,ht,rfl,ht'⟩ := hf
  let A' (k : Bool) := if k then A else C
  let U' (k : Bool) := if k then U else V
  let X (k : Bool) := if k then S else T
  let Y (k : Bool) := (X k).indicator (fun _ => (1:ℝ))
  have hm (k) : Measurable (Y k) :=
    measurable_const.indicator (by cases k; exact ht; exact hs)
  have hi : iIndepFun (fun k z => Y k (m.data W φ i b j z)) (supply P) := by
    refine Alarm.separated_groups W φ i m b j hj A' U' ?_ ?_ ?_ Y hm ?_
    · intro k; cases k; exact hc; exact ha
    · intro k; cases k; exact hv; exact hu
    · intro k l h
      cases k <;> cases l
      · exact (h rfl).elim
      · exact hd.symm
      · exact hd
      exact (h rfl).elim
    intro k u v huv
    have hh : u ∈ X k ↔ v ∈ X k := by
      cases k
      · exact ⟨ht' u v huv,ht' v u (fun l z hz => (huv l z hz).symm)⟩
      exact ⟨hs' u v huv,hs' v u (fun l z hz => (huv l z hz).symm)⟩
    by_cases h : u ∈ X k
    · simp [Y,h,hh.mp h]
    simp [Y,h,mt hh.mpr h]
  have hY (k : Bool) : Measurable (fun z => Y k (m.data W φ i b j z)) :=
    (hm k).comp (m.data_measurable W φ i b j)
  have eq (k : Bool) : (fun z => Y k (m.data W φ i b j z)) ⁻¹' ({1} : Set ℝ) =
      m.data W φ i b j ⁻¹' X k := by
    ext z
    by_cases h : m.data W φ i b j z ∈ X k <;> simp [Y,h]
  have h := (indepFun_iff_indepSet_preimage (hY true) (hY false)).mp
    (hi.indepFun (show true ≠ false by decide)) {1} {1}
      (measurableSet_singleton _) (measurableSet_singleton _)
  rw [eq,eq] at h
  exact h

end Critical.Shield.Method
