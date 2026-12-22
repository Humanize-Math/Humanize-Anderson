import Critical.LocalUpperIndep

/-! Pairwise separation with different cell indices and different
observation radii. Both events in a pair are read from a common finite
input array, using the larger of the two radii. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

private theorem factor_major {x : UnitTorus} {R : ℝ} (hR : 0 < R)
    {j l : ℕ} (hj : j ≤ l) (hl : l < r.k) :
    let E := testing (2*(R*Real.sqrt (r.t (l+1)))) x
    ∃ T : Set (Fin (l+2) → RegionalNoiseSample E), MeasurableSet T ∧
      m.major W φ i r B c d a hn j x (R*Real.sqrt (r.t (j+1))) =
        (fun ω => parts E (m.data W φ i r l ω)) ⁻¹' T := by
  intro E
  let ρ := R*Real.sqrt (r.t (j+1))
  have hr : 0 < ρ := mul_pos hR (Real.sqrt_pos.mpr (r.pos _))
  have hb : testing (2*ρ) x ⊆ E := Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hj) hl)) hR.le) (by norm_num))
  letI : CompactSpace E := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : BorelSpace (Tape l) := inferInstance
  letI : PolishSpace (Tape l) := inferInstance
  let view (u : Tape l) : Tape j := fun z => u (Fin.castLE (Nat.add_le_add_right hj 2) z)
  have hm : Measurable view := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let S := view ⁻¹' m.upper i r B c d a hn j x ρ
  let f : Tape l → Fin (l+2) → RegionalNoiseSample E := parts E
  have hf : Measurable f := parts_measurable E
  have hs : MeasurableSet S := (m.upper_measurable i r B c d a hn j x ρ).preimage hm
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have hh : parts (testing (2*ρ) x) (view v) = parts (testing (2*ρ) x) (view u) := by
      funext k
      ext z
      exact congrArg (fun h : RegionalNoiseSample E => h ⟨z.val,hb z.property⟩)
        (congrFun he (Fin.castLE (Nat.add_le_add_right hj 2) k))
    apply hv
    change 0 < (volume : Measure UnitTorus)
      (m.hit i r B c d a hn j x (completeAt j x ρ (view v)))
    rw [completeAt_local j x hr (view v) (view u) hh]
    exact hu
  obtain ⟨T,ht,hc,hT⟩ :=
    (hs.analyticSet_image hf).measurablySeparable (hs.compl.analyticSet_image hf) hd
  refine ⟨T,hT,Set.Subset.antisymm ?_ ?_⟩
  · intro u hu
    exact ht (Set.mem_image_of_mem f (show m.data W φ i r l u ∈ S from hu))
  intro u hu
  by_contra hv
  exact Set.disjoint_left.mp hc (Set.mem_image_of_mem f
    (show m.data W φ i r l u ∈ Sᶜ from hv)) hu

theorem mixed_independent {L K : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (hk : 0 < K)
    (r : Mesh s N (micro L B i)) {j l : ℕ} (hj : j < r.k) (hl' : l < r.k)
    (x y : UnitTorus)
    (hd : (4*K+m.separation φ L B)*Real.sqrt (r.t (max j l+1)) < dist x y) :
    IndepSet
      (m.major W φ i r B c d a hn j x (K*Real.sqrt (r.t (j+1))))
      (m.major W φ i r B c d a hn l y (K*Real.sqrt (r.t (l+1)))) (supply P) := by
  let k := max j l
  let R := 2*(K*Real.sqrt (r.t (k+1)))
  have ht : k < r.k := max_lt hj hl'
  have hu : 0 ≤ R := by unfold R; positivity
  have hD : 2*(R+m.padding φ i r k) < dist x y := by
    change (4*K+m.separation φ L B)*Real.sqrt (r.t (k+1)) < dist x y at hd
    unfold R
    linarith only [m.separation_bound φ i r hl hb le_rfl k ht,hd,m.cellRadius_pos r zero_lt_one k]
  obtain ⟨T,ht',he⟩ := m.factor_major W φ i r B c d a hn (x := x) hk (le_max_left j l) ht
  obtain ⟨S,hs,hf⟩ := m.factor_major W φ i r B c d a hn (x := y) hk (le_max_right j l) ht
  have hm (z : UnitTorus) :=
    (parts_measurable (d := k+2) (testing R z)).comp (m.data_measurable W φ i r k)
  rw [he,hf]
  exact (indepFun_iff_indepSet_preimage (hm x) (hm y)).mp
    (m.parts_independent W φ i r k ht x y hu hD) T S ht' hs

end Method
end Critical.Shield
