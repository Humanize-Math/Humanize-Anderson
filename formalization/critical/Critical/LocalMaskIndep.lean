import Critical.LocalMaskFactor

/-! Independence of two cell activations in the same realization.
The two cells can be at different layers. The separation is measured
at the larger radius, up to the extra mollifier support. -/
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

variable (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

private theorem active_factor_larger (hn' : 1 ≤ n) {j l : ℕ} (hj : j ≤ l) (hl : l < r.k)
    (t : Fin (r.tiles j).n) :
    let E := testing (m.cellRadius r n l) ((r.tiles j).center t)
    ∃ T : Set (Fin (l+2) → RegionalNoiseSample E), MeasurableSet T ∧
      m.active W φ i r B c d a hn j t =
        (fun ω => parts E (m.data W φ i r l ω)) ⁻¹' T := by
  intro E
  let S := testing (m.cellRadius r n j) ((r.tiles j).center t)
  have he : S ⊆ E := Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hj) hl))
      (add_pos (mul_pos m.dependency_pos hn) zero_lt_one).le)
  let inc : C(S,E) := ⟨Set.inclusion he,continuous_inclusion he⟩
  let project : (Fin (l+2) → RegionalNoiseSample E) →
      (Fin (j+2) → RegionalNoiseSample S) :=
    fun z b => (z (Fin.castLE (Nat.add_le_add_right hj 2) b)).comp inc
  have hp : Measurable project :=
    measurable_pi_lambda _ fun _ =>
      (ContinuousMap.continuous_precomp (Z := ℝ) inc).measurable.comp (measurable_pi_apply _)
  obtain ⟨T,ht,hT⟩ := m.active_factor W φ i r B c d a hn j hn' (hj.trans_lt hl) t
  exact ⟨project ⁻¹' T,ht.preimage hp,hT⟩

theorem active_independent (hn' : 1 ≤ n) {j k : ℕ} (hj : j < r.k) (hk : k < r.k)
    (p : Fin (r.tiles j).n) (q : Fin (r.tiles k).n)
    (hd : 2*(m.cellRadius r n (max j k) + m.padding φ i r (max j k)) <
      dist ((r.tiles j).center p) ((r.tiles k).center q)) :
    IndepSet (m.active W φ i r B c d a hn j p) (m.active W φ i r B c d a hn k q)
      (supply P) := by
  let l := max j k
  let x := (r.tiles j).center p
  let y := (r.tiles k).center q
  have hl : l < r.k := max_lt hj hk
  obtain ⟨T,ht,he⟩ := m.active_factor_larger W φ i r B c d a hn hn' (le_max_left j k) hl p
  obtain ⟨S,hs,hf⟩ := m.active_factor_larger W φ i r B c d a hn hn' (le_max_right j k) hl q
  have hh := m.parts_independent W φ i r l hl x y (m.cellRadius_pos r hn l).le hd
  have hm (z : UnitTorus) :=
    (parts_measurable (d := l+2) (testing (m.cellRadius r n l) z)).comp
      (m.data_measurable W φ i r l)
  rw [he,hf]
  exact (indepFun_iff_indepSet_preimage (hm x) (hm y)).mp hh T S ht hs

theorem active_pair (hn' : 1 ≤ n) {j k : ℕ} (hj : j < r.k) (hk : k < r.k)
    (p : Fin (r.tiles j).n) (q : Fin (r.tiles k).n)
    (hd : 2*(m.cellRadius r n (max j k) + m.padding φ i r (max j k)) <
      dist ((r.tiles j).center p) ((r.tiles k).center q)) :
    (supply P).real (m.active W φ i r B c d a hn j p ∩ m.active W φ i r B c d a hn k q) =
      (supply P).real (m.active W φ i r B c d a hn j p) *
        (supply P).real (m.active W φ i r B c d a hn k q) := by
  rw [Measure.real,(m.active_independent W φ i r B c d a hn hn' hj hk p q hd).measure_inter_eq_mul,
    ENNReal.toReal_mul]
  rfl

end Method
end Critical.Shield
