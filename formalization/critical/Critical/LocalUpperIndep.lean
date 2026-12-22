import Critical.LocalUpperRange
import Critical.LocalMaskScale

/-! Exact independence of the intermediate events at fixed multiples of
the physical radius. No stability hypothesis is needed for independence
itself. It is used in their pointwise sandwich. -/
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
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

private theorem major_factor {x : UnitTorus} {R : ℝ} (hR : 0 < R) :
    let E := testing (2*R) x
    ∃ T : Set (Fin (j+2) → RegionalNoiseSample E), MeasurableSet T ∧
      m.major W φ i r B c d a hn j x R =
        (fun ω => parts E (m.data W φ i r j ω)) ⁻¹' T := by
  intro E
  letI : CompactSpace E := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : BorelSpace (Tape j) := inferInstance
  letI : PolishSpace (Tape j) := inferInstance
  let S := m.upper i r B c d a hn j x R
  let f : Tape j → Fin (j+2) → RegionalNoiseSample E := parts E
  have hf : Measurable f := parts_measurable E
  have hs : MeasurableSet S := m.upper_measurable i r B c d a hn j x R
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    apply hv
    change 0 < (volume : Measure UnitTorus) (m.hit i r B c d a hn j x (completeAt j x R v))
    rw [completeAt_local j x hR v u he]
    exact hu
  obtain ⟨T,ht,hc,hT⟩ :=
    (hs.analyticSet_image hf).measurablySeparable (hs.compl.analyticSet_image hf) hd
  refine ⟨T,hT,Set.Subset.antisymm (fun u hu => ht (Set.mem_image_of_mem f hu)) ?_⟩
  intro u hu
  by_contra hv
  exact Set.disjoint_left.mp hc (Set.mem_image_of_mem f (Set.mem_compl hv)) hu

theorem major_independent (hj : j < r.k) (x y : UnitTorus) {R : ℝ} (hR : 0 < R)
    (hd : 2*(2*R + m.padding φ i r j) < dist x y) :
    IndepSet (m.major W φ i r B c d a hn j x R) (m.major W φ i r B c d a hn j y R)
      (supply P) := by
  obtain ⟨T,ht,he⟩ := m.major_factor W φ i r B c d a hn j (x := x) hR
  obtain ⟨S,hs,hf⟩ := m.major_factor W φ i r B c d a hn j (x := y) hR
  have hm (z : UnitTorus) :=
    (parts_measurable (d := j+2) (testing (2*R) z)).comp (m.data_measurable W φ i r j)
  rw [he,hf]
  exact (indepFun_iff_indepSet_preimage (hm x) (hm y)).mp
    (m.parts_independent W φ i r j hj x y (by positivity : 0 ≤ 2*R) hd) T S ht hs

theorem joint_price (hj : j < r.k) (p q : Fin (r.tiles j).n) {R : ℝ} (hR : 0 < R)
    (hp : m.Stable i r B c d a hn j ((r.tiles j).center p) R)
    (hq : m.Stable i r B c d a hn j ((r.tiles j).center q) R)
    (hd : 2*(2*R + m.padding φ i r j) < dist ((r.tiles j).center p) ((r.tiles j).center q)) :
    (supply P).real (m.active W φ i r B c d a hn j p ∩ m.active W φ i r B c d a hn j q) ≤
      (supply P).real (m.loose W φ i r B c d a hn j ((r.tiles j).center p)) *
      (supply P).real (m.loose W φ i r B c d a hn j ((r.tiles j).center q)) := by
  have hh := m.major_independent W φ i r B c d a hn j hj _ _ hR hd
  refine (measureReal_mono (Set.inter_subset_inter
    (m.active_major W φ i r B c d a hn j p hR hp)
    (m.active_major W φ i r B c d a hn j q hR hq))).trans ?_
  rw [Measure.real,hh.measure_inter_eq_mul,ENNReal.toReal_mul]
  exact mul_le_mul (measureReal_mono (m.major_loose W φ i r B c d a hn j hR hp))
    (measureReal_mono (m.major_loose W φ i r B c d a hn j hR hq)) measureReal_nonneg measureReal_nonneg


theorem fixed_independent {L K : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (hk : 0 < K)
    (r : Mesh s N (micro L B i)) (hj : j < r.k) (x y : UnitTorus)
    (hd : (4*K + m.separation φ L B) * Real.sqrt (r.t (j+1)) < dist x y) :
    IndepSet
      (m.major W φ i r B c d a hn j x (K*Real.sqrt (r.t (j+1))))
      (m.major W φ i r B c d a hn j y (K*Real.sqrt (r.t (j+1)))) (supply P) := by
  have he := m.separation_bound φ i r hl hb le_rfl j hj
  have hw := Real.sqrt_pos.mpr (r.pos (j+1))
  apply m.major_independent W φ i r B c d a hn j hj x y (mul_pos hk hw)
  linarith only [he,hd,m.cellRadius_pos r zero_lt_one j]

end Method
end Critical.Shield
